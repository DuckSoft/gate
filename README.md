# Gate

[![Gate CI](https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fpeigongdsd%2Fgate%2Fci-badge%2Fstatus.json)](https://github.com/peigongdsd/gate/actions/workflows/ci.yml)
[![Docs](https://img.shields.io/badge/docs-peigongdsd.github.io%2Fgate-18867c)](https://peigongdsd.github.io/gate/)
[![License: GPL-3.0-only](https://img.shields.io/badge/license-GPL--3.0--only-blue.svg)](LICENSE)
[![Built on Pingora](https://img.shields.io/badge/built%20on-Pingora-orange.svg)](https://github.com/cloudflare/pingora)
[![NixOS module](https://img.shields.io/badge/NixOS-module-5277C3.svg?logo=nixos&logoColor=white)](nix/module.nix)

Gate compiles your NixOS configuration into a host-specific reverse proxy built
on [Cloudflare’s Pingora](https://github.com/cloudflare/pingora). With native
OpenID Connect and per-route access policies, Gate also works as an
**[identity-aware proxy (IAP)](https://peigongdsd.github.io/gate/concepts/iap/authentication-and-authorization/)**
for applications without their own sign-in.

**[Documentation](https://peigongdsd.github.io/gate/) · [Guides](https://peigongdsd.github.io/gate/guides/first-site/) · [Configuration](https://peigongdsd.github.io/gate/configuration/) · [Internals](https://peigongdsd.github.io/gate/internals/architecture/)**

> [!WARNING]
> **Native OIDC (IAP) and HTTP/3 are experimental.** Options and authorization
> behavior may change between releases. Test both allowed and denied requests
> with your identity provider before deploying or upgrading.

## At a glance

If you have used `services.nginx` or `services.caddy` on NixOS, `services.gate`
will feel familiar—except Nix validates every reference and compiles your routes
directly into the binary:

```nix
services.gate = {
  enable = true;
  listeners.https = { addresses = [ "0.0.0.0" "::" ]; port = 443; protocol = "https"; openFirewall = true; };
  upstreams.dashboard.endpoints = [ { address = "127.0.0.1"; port = 3000; } ];
  virtualHosts."app.example.net" = {
    publicOrigin = "https://app.example.net";
    listeners = [ "https" ];
    tls.useACMEHost = "app.example.net";
    access = "public";
    locations."/" = { proxyTo = "dashboard"; websocket = true; };
    locations."/healthz" = { match = "exact"; returnStatus = 204; };
  };
};
```

## Why Gate?

On NixOS, the module running a service already knows its port, and a shared
module can supply listeners and sign-in policies across apps. Once Nix merges
those declarations, it knows the exact proxy this machine needs—so Gate compiles
them into a Rust executable that rolls back atomically with your NixOS
generation.

- **Single-pass compiled routing.** Literal paths, segment prefixes, exclusions,
  and regex captures compile at build time into a tagged deterministic finite
  automaton (TDFA). No runtime regex backtracking or config parsing.
- **Modern networking & boundaries.** Serves HTTP/1.1, HTTP/2, WebSockets, and
  experimental HTTP/3. Bind listeners strictly to Tailscale, Nebula, Yggdrasil,
  or any Linux interface via `SO_BINDTODEVICE`.
- **Zero-restart TLS.** Terminates TLS with `rustls` (`aws-lc-rs`) using NixOS
  ACME (HTTP-01 or DNS-01), `tailscale cert`, or manual PEM files. Gate reloads
  renewed certificates without dropping connections.
- **Static files.** Point [`file.root`](https://peigongdsd.github.io/gate/reference/virtual-hosts/actions/#serving-files)
  at a Nix-built site. Gate prepares Brotli and gzip variants and their ETags
  at build time.
- **Prometheus metrics.** Add [a metrics location](https://peigongdsd.github.io/gate/reference/virtual-hosts/locations/#prometheus-metrics)
  to a loopback or protected host. Choose which sites and measurements to expose.
- **Built-in access control.** Native OIDC with typed claims, local `redb`
  sessions, and shared callbacks; `forwardAuth` delegation (e.g. OAuth2 Proxy);
  and Nginx-compatible signed download links.

## How it works

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/architecture-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/architecture-light.svg">
  <img alt="Gate compilation and runtime architecture" src="docs/assets/architecture-light.svg">
</picture>

See [Architecture](https://peigongdsd.github.io/gate/overview/architecture/) and
[Internals](https://peigongdsd.github.io/gate/internals/architecture/) for the
full compilation pipeline, concurrency model, and formal TDFA specification.

## Documentation

| Section | What it covers |
| --- | --- |
| [Guides](https://peigongdsd.github.io/gate/guides/first-site/) | Progressive tutorials from localhost to HTTPS/ACME, Tailscale, OIDC, and `forwardAuth` |
| [Configuration](https://peigongdsd.github.io/gate/configuration/) | Complete NixOS option reference with Nix-evaluated examples |
| [Concepts](https://peigongdsd.github.io/gate/concepts/request-lifecycle/) | Request lifecycle, routing precedence, transports, TLS, IAP, and signed links |
| [Operations](https://peigongdsd.github.io/gate/operations/deployment/) | Deployment, CLI, logging, timeouts, certificate renewal, secrets, and troubleshooting |
| [Internals](https://peigongdsd.github.io/gate/internals/architecture/) | Pingora integration, Nix-to-Rust compilation, TDFA spec, HTTP/3, and `redb` storage |
| [Contributing](https://peigongdsd.github.io/gate/contributing/development-environment/) | Dev shell, Cargo & KVM VM tests, benchmarks, and release process |

## License

Gate is licensed under the [GNU General Public License, version 3 only](LICENSE)
(`GPL-3.0-only`). Dependencies retain their own licenses.
