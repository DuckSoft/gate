If you have configured `services.nginx` or `services.caddy` on NixOS, most of
Gate's configuration will feel familiar: declarative `virtualHosts.<host>`,
`locations.<path>`, `forceSSL`, `serverAliases`, `security.acme` with
`useACMEHost`, multi-module composition across NixOS files, and atomic
rollbacks with `nixos-rebuild switch`. Even `signedLinks` matches Nginx's
`ngx_http_secure_link_module`.

## Coming from `services.nginx` or `services.caddy`

Gate intentionally makes four things explicit so Nix can validate your entire
proxy before compiling:

| Concept | `services.nginx` / `services.caddy` | `services.gate` |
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

Import `gate.nixosModules.gate` and `./proxy.nix` in your NixOS flake (see
[Installation](/gate/overview/installation/)).

## Inspect before activating

Build the compiled binary and inspect its listeners and routes without starting
the service:

```bash
nix build .#nixosConfigurations.<host>.config.system.build.gate
./result/bin/gate describe
```

You should see the `local` listener, the `localhost` virtual host, and both
exact routes (`/` and `/healthz`).

## Activate and verify

```bash
sudo nixos-rebuild switch --flake .#<host>
curl -4 http://localhost:8080/           # Hello from Gate!
curl -4 -I http://localhost:8080/healthz # 204 No Content
curl -4 -I http://localhost:8080/missing # 404 Not Found
```

Use `localhost` in the URL so the `Host` header matches `virtualHosts.localhost`.

## Next step

Proxy a real backend over public HTTPS with automatic ACME certificates in
[Public HTTPS reverse proxy](/gate/guides/https-reverse-proxy/).
