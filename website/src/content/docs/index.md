---
title: Gate
description: A reverse proxy compiled from your NixOS configuration.
---

Gate is a reverse proxy for NixOS built on Cloudflare’s Pingora. Declare a site
under `services.gate` and Nix builds a Rust executable for that machine.
The routes, backend pools and access rules travel with the system generation.

## What makes Gate different

- **Compiled, not parsed.** Nix validates every listener, host, upstream and
  access policy at build time, then compiles routes and regex captures into a
  single-pass tagged DFA (TDFA). There is no runtime config file and no regex
  backtracking.
- **Familiar NixOS modules.** Declarative `virtualHosts`, `locations`,
  `forceSSL` and `security.acme` integration compose across modules just like
  `services.nginx` or `services.caddy`, and roll back atomically with
  `nixos-rebuild`.
- **Network-boundary listeners.** Bind sockets directly to Tailscale, Nebula,
  Yggdrasil or any Linux interface with `SO_BINDTODEVICE`, interface-scoped
  firewall rules and automatic `tailscale cert` renewal.
- **Built-in access control.** Protect apps without their own sign-in using
  native OIDC (typed claims, local `redb` sessions and shared callbacks),
  `forwardAuth` delegation or Nginx-compatible signed download links.

## Where to start

| Goal | Start here |
| --- | --- |
| Build your first site (or migrate from nginx / Caddy) | [Your first local site](/gate/guides/first-site/) |
| Understand what Nix compiles vs. what changes at runtime | [Architecture](/gate/overview/architecture/) |
| Check supported protocols, transports and platforms | [Compatibility](/gate/overview/compatibility/) |
| Browse all 144 NixOS options with checked examples | [Configuration structure](/gate/configuration/) |
| Learn how routing, TLS, OIDC and sessions work | [Request lifecycle](/gate/concepts/request-lifecycle/) |
| Operate, inspect and troubleshoot `gate.service` | [Deployment and upgrades](/gate/operations/deployment/) |
| Dive into the TDFA compiler, HTTP/3 and concurrency | [Internals](/gate/internals/architecture/) |

:::caution[Experimental features]
Gate’s identity-aware proxy (IAP) is still under design. Test allowed and
denied requests with your issuer before deploying. HTTP/3 is also experimental.
:::
