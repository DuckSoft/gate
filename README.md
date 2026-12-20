<h1 align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/banner-dark.svg">
    <img src="docs/assets/banner-light.svg" alt="Gate" width="100%">
  </picture>
</h1>

<p align="center">
  <strong>Your reverse proxy, compiled by Nix.</strong><br>
  <em>A love letter by NixOS users, for NixOS users.</em>
</p>

<p align="center">
  <a href="https://peigongdsd.github.io/gate/guides/first-site/"><strong>Get started</strong></a> ·
  <a href="https://peigongdsd.github.io/gate/">Documentation</a> ·
  <a href="https://peigongdsd.github.io/gate/configuration/">Configuration</a> ·
  <a href="https://peigongdsd.github.io/gate/internals/verification/">Formal verification</a>
</p>

<p align="center">
  <a href="https://github.com/peigongdsd/gate/actions/workflows/ci.yml"><img alt="Gate CI" src="https://img.shields.io/endpoint?url=https%3A%2F%2Fraw.githubusercontent.com%2Fpeigongdsd%2Fgate%2Fci-badge%2Fstatus.json" /></a>
  <a href="https://peigongdsd.github.io/gate/"><img alt="Docs" src="https://img.shields.io/badge/docs-manual-a4381c" /></a>
  <a href="https://peigongdsd.github.io/gate/internals/verification/"><img alt="Lean 4 + Aeneas proofs" src="https://img.shields.io/badge/proofs-Lean%204%20%2B%20Aeneas-f4b497" /></a>
  <a href="LICENSE"><img alt="License: GPL-3.0-only" src="https://img.shields.io/badge/license-GPL--3.0--only-eadac0.svg" /></a>
</p>

Gate is an **identity-aware reverse proxy for NixOS** built on
[Cloudflare’s Pingora](https://github.com/cloudflare/pingora). It compiles
your routes, rewrite captures and OIDC access policies into a host-specific
Rust executable. We use **Lean 4 and Aeneas** to [verify the routing and
authorization core](#formally-verified-core).

## Why Gate?

On NixOS, your service modules already declare their ports, your network
config knows which interfaces take traffic, and shared policies already say
who gets in. Once Nix merges those modules, it knows the exact proxy this
machine needs.

**Why stop at generating a config file?**

Gate turns those declarations straight into native code. After compilation,
you get **native performance with guaranteed correctness**. Routes lower into
a single-pass automaton, OIDC policies into short-circuiting Rust dispatch,
and Prometheus metrics into pre-allocated slots—with zero runtime config
parsing or regex backtracking, and a Lean 4 + Aeneas verified core checking
the decision logic before the binary ever ships.

## At a glance

Here is a single virtual host with three tiers of access: signed-in users
reach the dashboard, only operators can open `/admin`, and monitoring probes
hit `/healthz` directly without signing in.

```nix
services.gate.virtualHosts."app.example.net" = {
  publicOrigin = "https://app.example.net";
  listeners = [ "http" "https" ];
  forceSSL = true;
  tls.useACMEHost = "app.example.net";
  access = "login";

  locations = {
    "/" = {
      proxyTo = "dashboard";
      websocket = true;
    };

    "/admin" = {
      proxyTo = "dashboard";
      access = "operators";
    };

    "/healthz" = {
      match = "exact";
      access = "public";
      returnStatus = 204;
    };
  };
};
```

An operator here means an employee in either `operators` or `admins`:

```nix
services.gate.accessPolicies.operators.oidc = {
  provider = "company";
  allow.all = [
    "employees"
    { any = [ "operators" "admins" ]; }
  ];
};
```

Gate handles the OIDC sign-in flow and evaluates policies locally against
typed session claims—the dashboard itself never needs to know OIDC exists.

These excerpts assume shared listeners, an ACME certificate, an upstream,
and an identity provider. See the [complete dashboard configuration](example-proxy.nix)
or [try Gate on localhost](https://peigongdsd.github.io/gate/guides/first-site/)
without an identity provider.

## What you can build

- **Private & public surfaces on the same box.** [Bind listeners](https://peigongdsd.github.io/gate/concepts/transports/)
  directly to Tailscale, Nebula, Yggdrasil, or any Linux interface with
  `SO_BINDTODEVICE`, serving internal and public sites side-by-side on the
  same port.
- **Shared identity-aware access across apps.** Reuse [OIDC policies](https://peigongdsd.github.io/gate/concepts/iap/authentication-and-authorization/)
  with typed claims, local `redb` sessions, and shared callbacks—or delegate
  to an existing auth service with `forwardAuth`.
- **Static sites & private downloads.** Serve Nix-store assets precompressed
  with Brotli and gzip, expose runtime directories contained by
  `openat2(RESOLVE_BENEATH)`, and gate downloads with Nginx-compatible signed
  links.
- **Zero-restart HTTPS & bounded metrics.** Proxy HTTP and WebSockets
  (including systemd socket-activated backends), reload [ACME or Tailscale certificates](https://peigongdsd.github.io/gate/concepts/tls/)
  live without dropping connections, and scrape compile-time Prometheus
  metrics with zero label lookup on the hot path.

Gate serves HTTP/1.1, HTTP/2, and WebSockets over HTTP/1.1. HTTP/3 is opt-in
and experimental.

## How it works

At build time, Gate compiles each host’s routes into a deterministic finite
automaton—no runtime regex engine and no backtracking. When a rewrite needs
captures from the URL, a **tagged DFA (TDFA)** records the byte offsets in
the same single pass over the canonical path.

The policy compiler lowers algebraic OIDC rules into short-circuiting Rust
dispatch functions, so a failing outer check (like missing `employees`
above) skips the remaining claim reads completely.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/assets/architecture-dark.svg">
  <source media="(prefers-color-scheme: light)" srcset="docs/assets/architecture-light.svg">
  <img alt="Gate compilation and runtime architecture" src="docs/assets/architecture-light.svg">
</picture>

[Explore the architecture](https://peigongdsd.github.io/gate/internals/architecture/) ·
[Read the routing specification](https://peigongdsd.github.io/gate/internals/routing-compiler/tdfa-specification/) ·
[Performance characteristics](https://peigongdsd.github.io/gate/internals/performance/)

## Formally verified core

Reverse-proxy bugs love the exact places where routing, path normalization,
regex captures, and auth policies meet. Gate extracts its production Rust
directly into **Lean 4** via **Aeneas** (**162 modules, 456 audited
theorems**, standard axioms only, zero `sorry`) to prove:

- **TDFA routing & captures** — single-pass route selection, capture bounds,
  and compile-time translation validation for host builders.
- **Algebraic IAP** — OIDC policy resolution, Rust code emission, and
  short-circuit runtime claim evaluation (`Snapshot`).
- **Daemon runtime guards** — RFC path canonicalization (`path::canon_bytes`)
  and fail-closed slice-bounds checks (`bounds::*`).

You can also [check the generated code for your own NixOS site offline](https://peigongdsd.github.io/gate/internals/verification/#check-a-configured-site)
(`gateWithTdfaCheck` and `gateWithPolicyCheck`).

For full transparency, the [proof map](verification/ARCHITECTURE.md) documents
both the trusted computing base (`rustc`, Pingora, `rustls`, `redb`, your IdP)
and the three remaining [external glue obligations](verification/Contract/README.md#remaining-proof-work)
(imperative host-stage sequencing, the `regex-syntax` AST frontend, and Nix
module evaluation).

## Documentation

- [Get started](https://peigongdsd.github.io/gate/guides/first-site/)
- [Configuration reference](https://peigongdsd.github.io/gate/configuration/)
- [Request lifecycle](https://peigongdsd.github.io/gate/concepts/request-lifecycle/)
- [Identity-aware access](https://peigongdsd.github.io/gate/concepts/iap/authentication-and-authorization/)
- [Deployment and operations](https://peigongdsd.github.io/gate/operations/deployment/)
- [Formal verification](https://peigongdsd.github.io/gate/internals/verification/)
- [Contributing and testing](https://peigongdsd.github.io/gate/contributing/development-environment/)

## License

Gate is licensed under the [GNU General Public License, version 3 only](LICENSE)
(`GPL-3.0-only`). Dependencies retain their own licenses.
