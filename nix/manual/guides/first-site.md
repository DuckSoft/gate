If you use `services.nginx` or `services.caddy` on NixOS, you can keep
the same habit of declaring a site alongside its application. Gate reads
`services.gate` options. To try it alongside an existing proxy, start on
a free loopback port.

## Coming from `services.nginx` or `services.caddy`

These are the main choices when moving a site to Gate.

| Concept | `services.nginx` example | `services.gate` |
| --- | --- | --- |
| Ports and interfaces | Implicit `:80`/`:443` or per-vhost `listen` | Named `listeners` (and optional `transports` for Tailscale, Nebula, Yggdrasil, or Linux interfaces) |
| Backends | Inline `proxyPass = "http://..."` | Named `upstreams` pools referenced by `proxyTo` |
| Host identity & access | Optional / open by default | Explicit `publicOrigin` and `access` (`"public"` or a named policy) on every virtual host |
| Regexes & customization | `~` location keys and raw `extraConfig` | Ordered `patterns` list and typed route options (no raw config escape hatch) |

Configuration changes compile a new Gate binary and restart `gate.service` on
`nixos-rebuild switch`. `systemctl reload gate.service` reloads TLS certificates
only.

## A minimal localhost site

Start with a complete NixOS module that serves a static text file at `/` and a
`204` health check at `/healthz` on `http://localhost:8080`. It requires no
backend, no TLS certificates, and no firewall changes.

<!-- gate:main -->

Save this as `proxy.nix` next to `flake.nix`. Import `gate.nixosModules.gate` and `./proxy.nix` in your NixOS flake (see
[Installation](/gate/overview/installation/)).

## Inspect before activating

Use your NixOS configuration name in place of `web`. If the flake is in
Git, run `git add proxy.nix` first. Inspect the binary before starting it.

```bash
nix build .#nixosConfigurations.web.config.system.build.gate
./result/bin/gate describe
```

You should see the `local` listener, the `localhost` virtual host, and both
exact routes (`/` and `/healthz`).

## Activate and verify

```bash
sudo nixos-rebuild switch --flake .#web
curl -4 http://localhost:8080/           # Hello from Gate!
curl -4 -I http://localhost:8080/healthz # 204 No Content
curl -4 -I http://localhost:8080/missing # 404 Not Found
```

Use `localhost` in the URL so the `Host` header matches `virtualHosts.localhost`.

## Where to go next

Each of these modules extends the site above. Add one or combine all three.
Import the files alongside `proxy.nix` and add them to Git before rebuilding.

- [Serve a Nix-built site](/gate/guides/static-site/) at `/docs`.
- [Start a backend on demand](/gate/guides/socket-activation/) at `/reports`.
- [Scrape Gate with Prometheus](/gate/guides/prometheus/) on a second listener.

For a public site, continue with [Public HTTPS reverse proxy](/gate/guides/https-reverse-proxy/).
