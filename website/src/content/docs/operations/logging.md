---
title: Logging and observability
description: Configuring RUST_LOG and accessLog, reading journald output, inspecting daemon state with gate status, and querying Prometheus metrics.
---

Gate writes structured log lines to `stderr` using Rust's `log` and `env_logger`
crates, which systemd captures in the journal for `gate.service`.

## Log levels and `RUST_LOG`

By default, Gate initializes `env_logger` with the filter `"info"`. Override it
per module or target via systemd environment configuration:

```nix
# Configuration fragment for verbose auth debugging
{
  systemd.services.gate.environment.RUST_LOG = "info,gate::auth=debug";
}
```

### Log targets

| Target | Level | What is logged |
| --- | --- | --- |
| `gate::access` | `info` | One line per completed request when `services.gate.accessLog = true`. |
| `gate::auth` | `info`, `warn`, `debug` | OIDC and forward-auth outcomes (`host=... stage=... outcome=rejected\|unavailable`, `provider=... stage=... outcome=failed`), plus `debug`-level claim extraction mismatches. |
| `gate::device` / runtime | `info`, `warn`, `error` | Device-bound listener state transitions (`waiting`, `active`, `retrying`), certificate refresh warnings, `openat2` availability warnings, HTTP/3 connection close (`debug`) and panics (`error`), and fatal listener exits. |

## Access logging (`services.gate.accessLog`)

When `services.gate.accessLog = true`, Gate emits one line per request on
completion:

```text
listener=public host=app.example.net route=/api status=200
```

If a request failed before binding a host or selecting a route, the missing
field is logged as `-`.

:::note[Privacy by design]
Access logs intentionally omit raw request paths, query strings, OIDC
authorization codes, tickets, and signed link parameters so sensitive URL
material does not leak into logs. Gate also clamps third-party HTTP/QUIC crate
targets (`pingora*`, `h3*`, `quinn*`, and `reqwest*`) to `warn` even when
`RUST_LOG=trace` or a submodule filter is configured, preventing upstream URIs
or injected query credentials from being logged.
:::

## Inspecting logs with `journalctl`

```bash
# Follow Gate logs live
journalctl -u gate.service -f

# Inspect only warnings and errors since last boot
journalctl -u gate.service -b -p warning

# Inspect Tailscale certificate renewal units (if tls.tailscale is enabled)
journalctl -u 'gate-tailscale-certs@*' -n 50
```

## Live health inspection

Use `gate status` to verify live certificate loading and device-bound listener
states without restarting the daemon:

```bash
pid=$(systemctl show gate.service -p MainPID --value)
sudo /proc/"$pid"/exe status
```

To verify that `gate.service` is ready and listening on its expected sockets:

```bash
systemctl status gate.service
ss -tulpn | grep gate
```

## Prometheus queries

For a complete scrape job and a way to test it, follow
[Scrape Gate with Prometheus](/gate/guides/prometheus/).

Add a [metrics location](/gate/reference/virtual-hosts/locations/#prometheus-metrics)
to a loopback or access-controlled host. Gate pre-allocates dense recording
slots and scrape projections from your compiled configuration—so there is no
label lookup on the request path and metric cardinality is bounded by
construction. The default `metrics = { };` includes
the following measurements. To collect just these families and the existing
upstream outcomes and connection times, use
`metrics.include = [ "activity" "upstreams" ];`. Neither family can be
filtered by virtual host. Scraping reads counters without dialing an upstream.

| Measurement | What it counts |
| --- | --- |
| `gate_downstream_connections_active{listener,transport}` | TCP streams handed to the application and established QUIC connections, including idle keep-alive. Excludes pending accepts and TLS negotiation. |
| `gate_requests_in_flight{listener}` | Requests in Gate, including local actions, sign-in, the scrape itself and active upgrades. |
| `gate_upstream_requests_in_flight{pool}` | Logical proxy requests from resolution through retries and body transfer. Excludes authentication subrequests. |
| `gate_upstream_checkouts_total{pool,kind}` | Successful checkouts, either `fresh` or `reused`. A failed connection attempt contributes neither. |
| `gate_upstream_response_header_duration_seconds{pool}` | Time from checkout to 101 or the first final upstream header. Includes upload and backend work. Excludes connection setup and response body transfer. |
| `gate_upstream_timeouts_total{pool,phase}` | Timed-out attempts in `resolve`, `connect`, `tls`, `read` or `write`. A 504 response from the application alone has no effect. |

**Are clients idle or busy?** Plot these two queries together. One HTTP/2
connection can carry many requests, then stay open after all finish.
An idle connection alone does not indicate a leak. Use a separate listener
for the scrape to keep it out of the listener under observation.

```text
sum by (listener) (gate_downstream_connections_active)
```

```text
sum by (listener) (gate_requests_in_flight)
```

**How long do headers take?** Compare p95 below with
`gate_upstream_connect_duration_seconds`, which measures fresh attempts
including failures. A real upstream 503 contributes a header sample.
A locally generated error before headers contributes none.

```text
histogram_quantile(0.95,
  sum by (le, pool) (rate(gate_upstream_response_header_duration_seconds_bucket[5m]))
)
```

**What fraction of checkouts reused a connection?** This ratio is undefined
when there were no successful checkouts. It cannot tell you the number of
live upstream sockets.

```text
sum by (pool) (rate(gate_upstream_checkouts_total{kind="reused"}[5m]))
/
sum by (pool) (rate(gate_upstream_checkouts_total[5m]))
```

**Which phase is timing out?** A retry can succeed after a timeout, so
compare this rate with final outcomes in `gate_upstream_requests_total`.

```text
sum by (pool, phase) (rate(gate_upstream_timeouts_total[5m]))
```

The extension adds 27 series per pool and two per listener, plus one for
each HTTP/3 listener. Labels come from configuration and fixed categories.
A scrape reads concurrent counters, so related measurements can change
between samples. Counters reset when the service restarts.

## See also

- [Command-line interface](/gate/operations/cli/)
- [General settings reference](/gate/reference/general/)
- [Troubleshooting](/gate/operations/troubleshooting/)
