---
title: HTTP/3 implementation
description: How Gate integrates Quinn and h3 with Pingora's custom downstream session API, handles cancellation and connection retirement, and differs from HTTP/1.1 and HTTP/2.
---

:::caution[Experimental feature]
HTTP/3 is experimental and opt-in per HTTPS listener (`http3 = true`).
:::

Pingora does not provide a native QUIC/HTTP/3 server. Gate implements HTTP/3 in
`src/quic.rs`, `src/quic/session.rs`, and `src/quic/transport.rs` using `quinn
0.11`, `h3 0.0.8`, `h3-quinn 0.0.10`, and `rustls 0.23`, then feeds every
parsed HTTP/3 stream directly into the same Pingora `ProxyHttp` pipeline used
by HTTP/1.1 and HTTP/2.

## TLS 1.3 and `Alt-Svc` advertisement

- `quic::bind` builds a `rustls::ServerConfig` with `tls::provider()`
  (`aws-lc-rs`), restricted strictly to **TLS 1.3** (`TLS13`) and ALPN `h3`,
  sharing the exact same `tls::Resolver` and certificate cache as TCP/TLS.
- For every virtual host attached to an `http3`-enabled listener,
  `ListenerHosts::new` precomputes `Alt-Svc: h3=":<public_port>"; ma=86400`,
  which Gate injects into proxied responses, local replies, and static file
  responses (including `304`).

## Bridging into Pingora (`src/quic/session.rs`)

`src/quic/session.rs` is the only module in Gate coupled to Pingora `=0.9.1`'s
custom downstream session API (`pingora::protocols::http::custom::server::Session`):

1. When Quinn accepts a QUIC connection, Gate validates SNI against
   `ListenerHosts` and constructs an `h3::server::Connection` over Gate's
   custom `transport::Transport`.
2. For each incoming HTTP/3 request stream, `quic::session::process`:
   - Enforces strict HTTP/3 framing: `https` scheme required, authority
     present, `CONNECT` rejected (`H3_MESSAGE_ERROR`), single valid numeric
     `Content-Length` if present (and body length checked against it), no
     forbidden HTTP/1 connection headers, and `TE` restricted to `"trailers"`.
   - Attaches the SNI-resolved `BoundHost` to `parts.extensions` (because
     custom sessions return `None` from `digest()`).
   - Wraps the stream in `quic::session::Downstream` and calls
     `app.process_new_http(ServerSession::new_custom(...), shutdown)`.
3. From `early_request_filter` onward, HTTP/3 executes the exact same routing,
   policy checks, OIDC/forward auth, static file, and upstream proxy logic as
   HTTP/1.1 and HTTP/2.

## Custom transport and cancellation (`src/quic/transport.rs`)

`h3-quinn`'s default wrapper hides Quinn's `SendStream::stopped()` future.
Gate's `transport::Transport` delegates QUIC control streams to
`h3_quinn::Connection`, but accepts bidirectional request streams directly via
`conn.accept_bi()` and stashes `send.stopped()` in `StreamState`:

- **Immediate cancellation propagation:** `serve()` races each request task
  against `send.stopped()`. If a client cancels a stream (`STOP_SENDING`) after
  sending `FIN`, Gate aborts the request task immediately—even while waiting on
  a silent upstream.
- **No clean `FIN` on truncated responses:** `Bidi::drop` resets the QUIC send
  stream with `H3_INTERNAL_ERROR` whenever `!self.finished`, preventing Quinn
  from signaling a misleading clean end-of-stream on aborted or failed
  responses.

## Connection timeouts and `RESET_BUDGET` retirement (`src/quic.rs`)

- **Transport keep-alive:** `5s` (`KEEP_ALIVE`).
- **H3 handshake, idle (no active streams), and header resolution:** `30s`
  (`IDLE`).
- **Stream body read, response write, and drain:** `60s` defaults (adjustable
  via `Session` setters).
- **Proactive retirement on stream resets:** to bound per-connection state
  retained by upstream `h3 0.0.8` (stream IDs on dropped resolvers) and
  `quinn 0.11.12` (`stopped()` waiters after local resets), Gate counts local
  resets in `StreamState`. Once `RESET_BUDGET` (**64**) is reached, Gate sends
  `GOAWAY` (`h3.shutdown(1)`), drains active streams for up to `60s`
  (`DRAIN_LIMIT`), waits `max(3 × rtt, 1s)` for `conn.closed()`, and closes the
  connection.

## Limitations vs. HTTP/1.1 and HTTP/2

| Capability | HTTP/1.1 & HTTP/2 | HTTP/3 in Gate |
| --- | --- | --- |
| `CONNECT` / WebSockets / `101 Switching Protocols` | Supported (WebSockets over HTTP/1.1) | Rejected (`H3_MESSAGE_ERROR` / `InternalError`) |
| Request trailers | Handled by Pingora | Consumed and discarded (Pingora lacks a custom request-trailer hook) |
| Response trailers | Supported | Supported (`write_trailers`) |
| Retry body buffering | Supported by Pingora (unused by Gate) | No-op (Gate only retries before connect) |
| `ssl_digest` | Populated by Pingora | `None`; `BoundHost` passed via `req_header().extensions` |

## See also

- [Concurrency model](/gate/internals/concurrency/)
- [Connection lifecycle and timeouts](/gate/operations/timeouts/)
- [Listeners reference](/gate/reference/listeners/)
