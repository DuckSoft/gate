---
title: Gate
description: A reverse proxy compiled from your NixOS configuration.
---

Gate is a reverse proxy for NixOS built on Cloudflare’s Pingora. Declare a site
under `services.gate` and Nix builds a Rust executable for that machine.
The routes, backend pools and access rules travel with the system generation.

## What makes Gate different

- **Compiled routing.** Gate turns each host’s rules into a deterministic
  automaton. When a winning rule needs regex captures, a tagged automaton
  records the byte ranges during the same pass over the path.
- **NixOS integration.** Use NixOS ACME for HTTPS, point an upstream at a
  systemd socket or serve a Nix-built directory with precompressed files.
  The resulting site rolls back with the system generation.
- **Network-boundary listeners.** Bind sockets directly to Tailscale, Nebula,
  Yggdrasil or any Linux interface with `SO_BINDTODEVICE`, interface-scoped
  firewall rules and automatic `tailscale cert` renewal.
- **Built-in access control.** Protect apps without their own sign-in using
  native OIDC (typed claims, local `redb` sessions, and shared callbacks),
  `forwardAuth` delegation, or Nginx-compatible signed download links.
- **Formally verified routing & policy core.** Gate's TDFA routing compiler,
  algebraic OIDC policy engine, path canonicalizer, and runtime bounds guards
  are verified in Lean 4 and Aeneas, with opt-in per-site checks
  (`gateWithTdfaCheck` and `gateWithPolicyCheck`) for your own NixOS builds.
- **Hardened defaults & bounded metrics.** Enforces `openat2(RESOLVE_BENEATH)`
  file containment, SNI/`Host` alignment, automatic header/cookie sanitization,
  and pre-allocated Prometheus series with zero label lookup on the request
  path.

## Where to start

| Goal | Start here |
| --- | --- |
| Build your first site (or migrate from nginx / Caddy) | [Your first local site](/gate/guides/first-site/) |
| Publish a directory and check browser caching | [Serve a Nix-built site](/gate/guides/static-site/) |
| Wake a service on its first request | [Start a backend on demand](/gate/guides/socket-activation/) |
| Check traffic, connection reuse and timeouts | [Scrape Gate with Prometheus](/gate/guides/prometheus/) |
| Understand what Nix compiles vs. what changes at runtime | [Architecture](/gate/overview/architecture/) |
| Check supported protocols, transports and platforms | [Compatibility](/gate/overview/compatibility/) |
| Browse the NixOS options with checked examples | [Configuration structure](/gate/configuration/) |
| Learn how routing, TLS, OIDC and sessions work | [Request lifecycle](/gate/concepts/request-lifecycle/) |
| Operate, inspect and troubleshoot `gate.service` | [Deployment and upgrades](/gate/operations/deployment/) |
| Review a configuration pinned to v0.5.0 | [Upgrade checklist](/gate/operations/deployment/#upgrading-from-v050) |
| Dive into the TDFA compiler, HTTP/3 and concurrency | [Internals](/gate/internals/architecture/) |
| Verify your site's routing & OIDC policies with Lean | [Formal verification](/gate/internals/verification/) |

:::caution[Experimental HTTP/3]
HTTP/3 support (`http3 = true` on HTTPS listeners) is experimental and opt-in.
:::
