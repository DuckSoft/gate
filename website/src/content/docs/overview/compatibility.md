---
title: Compatibility
description: Deployment targets and protocol boundaries for Gate.
---

The flake exports packages for `x86_64-linux` and `aarch64-linux`.
The NixOS module installs a systemd service. Pin Gate in `flake.lock` and
review changes to the [option reference](/gate/configuration/) when updating.

## Protocols

| Connection | Support |
| --- | --- |
| Client to Gate | HTTP/1.1 and HTTP/2. WebSocket upgrades use HTTP/1.1. |
| HTTP/3 | Experimental, opt in per HTTPS listener. Gate runs a separate QUIC frontend alongside Pingora. Allow UDP on the same port. |
| Gate to backend | [HTTP or HTTPS over TCP, or plain HTTP over a Unix socket](/gate/reference/upstreams/endpoints/). A Unix endpoint can name an existing path or a [systemd socket](/gate/guides/socket-activation/). |
| Device-bound listeners | Linux interfaces, including [Tailscale, Nebula and Yggdrasil](/gate/reference/transports/). The network service owns the device. |

## Identity providers

Native OpenID Connect is **highly experimental**. Check the issuer’s signing
algorithm, redirect URI, requested scopes and actual claim values. Providers
can use different names and types for groups. See [Claims](/gate/reference/oidc/providers/claims/).
An existing HTTP authentication service can stay in charge of sessions through
[forward authentication](/gate/reference/access-policies/forward-auth/).

## Moving a site

Gate reads its own `services.gate` declarations. An application’s
`configureNginx` option still configures nginx. Check which server owns
each port and which group can connect to any backend Unix socket.

Choose a free address and port while testing alongside another web server.
Compare exact paths, segment prefixes and regex precedence in
[Routing](/gate/reference/virtual-hosts/routing/). Check the canonical origin,
timeouts and forwarded headers before moving traffic.
