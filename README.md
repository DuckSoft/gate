# Gate

[![Gate CI](https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fpeigongdsd%2Fgate%2Fci-badge%2Fstatus.json)](https://github.com/peigongdsd/gate/actions/workflows/ci.yml)
[![License: GPL-3.0-only](https://img.shields.io/badge/license-GPL--3.0--only-blue.svg)](LICENSE)
[![Built on Pingora](https://img.shields.io/badge/built%20on-Pingora-orange.svg)](https://github.com/cloudflare/pingora)
[![NixOS module](https://img.shields.io/badge/NixOS-module-5277C3.svg?logo=nixos&logoColor=white)](nix/module.nix)

Gate compiles your NixOS configuration into a reverse proxy built on
[Cloudflare’s Pingora](https://github.com/cloudflare/pingora). With native
OpenID Connect and per-route access policies, Gate also works as an
**[identity-aware proxy (IAP)](docs/iap.md)** for applications without their own sign-in.

> [!WARNING]
> **Gate’s IAP is highly experimental and still under design.** Its Nix
> options and authorization behavior may change between releases. Before
> deploying or upgrading, test both allowed and denied requests with your
> identity provider, especially if you rely on [group membership](docs/iap.md#where-the-groups-come-from).

**[Getting started](docs/getting-started.md) · [Documentation](https://peigongdsd.github.io/gate/) · [Module options](docs/options.md)**

## Why Gate?

On NixOS, the module that runs a dashboard already knows its port. It can
declare the dashboard’s upstream and routes alongside the service. A shared
module can supply the HTTPS listener and sign-in policy for several apps.

Once Nix merges those declarations, it knows which proxy this machine needs.
Why stop at generating a configuration file?

Gate turns those declarations into a Rust executable specialized for the
host. You get Pingora behind a familiar NixOS interface, and the proxy rolls
back with the services it fronts.

## Features

- **Routing.** Match literal paths and regular expressions, rewrite URLs,
  redirect requests, serve static files and verify signed download links.
- **Access control.** Gate handles OIDC sign-in, session renewal and
  [policies based on groups and other claims](docs/iap.md#authorize-by-other-claims).
  It can also delegate access checks to an external service such as OAuth2 Proxy.
- **Networking.** Serve HTTP/1.1, HTTP/2, WebSockets over HTTP/1.1 and
  [experimental HTTP/3](docs/operations.md#http3-behavior). Bind listeners
  to Tailscale, Nebula, Yggdrasil or a Linux interface of your choice.
- **TLS.** NixOS ACME or Tailscale can obtain and renew certificates.
  Gate uses rustls for TLS and reloads certificates without restarting.
- **Upstreams.** Balance requests across backend pools over HTTP or HTTPS,
  or connect to local services over Unix sockets.

## Under the hood

```mermaid
flowchart TD
    A["NixOS modules"] --> B["Merge and validate services.gate"]
    B --> C["Generate typed Rust configuration"]
    C --> D["Compile routes"]
    C --> E["Generate group checks"]
    C --> F["Listener, host and upstream tables"]
    D --> G["Build with Cargo and Pingora"]
    E --> G
    F --> G
    G --> H["Run the host-specific binary as gate.service"]
```

### At build time

Nix checks references between listeners, hosts, policies and upstreams.
Gate’s route compiler turns each host’s paths and patterns into a tagged
deterministic finite automaton (TDFA). It selects a route and records the
captures needed for rewrites in a single pass over the path.

Group rules compile into short-circuiting Rust predicates. The build needs
no connection to your identity provider.

### At runtime

Gate’s asynchronous workers share the compiled configuration. Gate stores
native OIDC sessions in a local redb database. Route policies use the
claims from the latest sign-in or renewal. Each check runs locally.

As with nginx or Caddy on NixOS, you apply configuration changes through
`nixos-rebuild`. Changing a route or policy builds a new Gate binary and
restarts `gate.service` when you switch generations.

## Documentation

| Guide |
| --- |
| [Getting started](docs/getting-started.md) |
| [Configuration guide](docs/README.md) |
| [Identity-aware proxy (IAP)](docs/iap.md) |
| [Option reference](docs/options.md) |
| [Examples](docs/README.md#examples) |
| [Operations guide](docs/operations.md) |
| [Architecture](DESIGN.md) |
| [TDFA specification](docs/tdfa-spec.md) |
| [Contributing and testing](CONTRIBUTING.md) |

## License

Gate is licensed under the [GNU General Public License, version 3 only](LICENSE)
(`GPL-3.0-only`). Dependencies retain their own licenses.
