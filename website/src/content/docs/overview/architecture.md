---
title: Architecture
description: Follow a Nix declaration through the build and a request through Gate.
---

A NixOS generation contains the routing decisions Gate can make. Each
request supplies the listener, hostname, path and identity needed to choose
among them.

## From modules to an executable

1. Nix merges `services.gate` declarations from all imported modules. Gate checks
   references between components, listener bindings and route actions.
2. The renderer produces Rust source for the site. The routing compiler turns
   literal and regex matches into a deterministic automaton. Tags record the
   capture boundaries used by rewrites. The policy compiler resolves claim
   names for each OIDC client. No issuer needs to be reachable during a build.
3. Nix builds the executable and defines `gate.service`. Run `gate describe`
   on the built binary to inspect the site before activation.

## One request

For `GET /reports?year=2026` in the [dashboard example](/gate/configuration/),
Gate accepts the connection on `local` and finds `localhost` among the hosts
attached to that listener. The path `/reports` misses the exact health check
and matches the `/` prefix.

The route inherits public access. Gate selects an endpoint from `dashboard`
and forwards `/reports?year=2026`. A protected route would first check its
policy. A denial ends the request. Gate never searches for a more permissive
route after a denial.

## What changes at runtime?

| Change | How Gate picks it up |
| --- | --- |
| Routes, listeners, upstreams or policies | Rebuild and activate the new system generation. The service restarts with the new executable. |
| A store-backed site changes | Rebuild and switch. Nix prepares the files and Gate embeds their manifest. |
| A file changes in a runtime directory | Gate reads the file on request. See [Direct file reads](/gate/reference/virtual-hosts/actions/#direct-file-reads). |
| A socket-activated backend exits | The next connection can [wake it again](/gate/guides/socket-activation/). |
| Renewed certificates at the configured paths | Reload `gate.service` to read the new files. |
| A client secret loaded by systemd | Replace the file and restart the service to load the credential. |
| A user’s team membership | Native OIDC reads claims at login and successful renewal. Existing sessions can retain older values. |

Keep private material in runtime files. The generated source can contain
their paths. Persistent OIDC session data lives in Gate’s redb database.

## Formal verification

Because Gate compiles routes, access policies, and upstream request
transformations into host-specific Rust at build time, its core decision logic
is universally verified in **Lean 4** using **Aeneas**: the TDFA routing
compiler (with compile-time translation validation for host builders), the
algebraic OIDC policy compiler and claim reader, and the daemon's path
canonicalizer, runtime bounds guards, and upstream request transformation
kernels—with zero Lean dependency in your NixOS build closure. See
[Formal verification](/gate/internals/verification/) for what is proved and
where the trust boundary lies.

For implementation details, see the [design notes](https://github.com/peigongdsd/gate/blob/main/DESIGN.md)
and [routing specification](https://github.com/peigongdsd/gate/blob/main/docs/tdfa-spec.md).
