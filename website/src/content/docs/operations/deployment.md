---
title: Deployment and upgrades
description: How Gate builds into a NixOS generation, runs under systemd, handles restarts vs. reloads, and rolls back on upgrades.
---

Because Gate compiles your `services.gate` configuration directly into a
host-specific Rust executable, deployment and upgrades follow the standard
NixOS generation lifecycle.

## Building and inspecting before activation

Before switching a production host, you can evaluate and inspect the generated
site source or compiled binary:

```bash
# Build only the generated Rust site source (validates all Nix assertions)
nixos-rebuild build --flake .#<host> -A config.system.build.gateSource

# Build the compiled Gate executable and inspect its compiled routes
nix build .#nixosConfigurations.<host>.config.system.build.gate
./result/bin/gate describe
```

Both `system.build.gateSource` and `system.build.gate` enforce all Nix module
assertions eagerly—invalid listener bindings, missing upstreams, or bad route
rules fail the build before activation.

## Systemd service architecture

When `services.gate.enable = true`, the NixOS module creates the `gate` system
user/group and defines `gate.service`:

| Setting | Value | Meaning |
| --- | --- | --- |
| `Type` | `notify` | Systemd waits for `READY=1` (up to `TimeoutStartSec = 35`) |
| `ExecStart` | `${package}/bin/gate serve` | Starts Pingora, HTTP/3 listeners, and device supervisors |
| `ExecReload` | `${package}/bin/gate reload-certificates` | Reloads TLS PEM files only over `/run/gate/control.sock` |
| `TimeoutStartSec` / `TimeoutStopSec` | `35` / `45` | Leaves room for Gate's 25s readiness check and 5s + 30s graceful shutdown |
| `Restart` / `RestartSec` | `on-failure` / `3` | Automatically restarts after unexpected listener or process failure |
| `RuntimeDirectory` | `gate` (`0700`) | Holds `/run/gate/control.sock` |
| `StateDirectory` | `gate` (`0700`, when `accessPolicies != {}`) | Holds `/var/lib/gate/sessions.redb` |
| `SSL_CERT_FILE` | `config.security.pki.caBundle` | System CA bundle for cert verification and OIDC HTTPS calls |

### Sandboxing and capabilities

`gate.service` runs with `NoNewPrivileges = true`, `ProtectSystem = "strict"`,
`ProtectHome = true`, `PrivateTmp = true`, and `UMask = "0077"`.

- If **any** resolved listener uses a port `< 1024`, Nix grants
  `CAP_NET_BIND_SERVICE` (both bounding and ambient). Otherwise the capability
  set is empty.
- `SupplementaryGroups` automatically includes `services.gate.supplementaryGroups`,
  ACME certificate groups for `enableACME` or `useACMEHost`, and `readGroup` for `tls.files`.
- `LoadCredential` mounts `oidc-<name>` and `signed-<name>` secrets under
  `$CREDENTIALS_DIRECTORY` without exposing them in the Nix store.

## Restart vs. reload behavior

| What changed | Required action | Connection impact |
| --- | --- | --- |
| Routes, listeners, upstreams, timeouts, or access policies | `nixos-rebuild switch` (restarts `gate.service`) | Active connections drain for up to `5s` grace + `30s` graceful timeout before stopping. Pingora zero-downtime binary upgrade (`-u`) is not used. |
| Renewed TLS certificate files at existing paths | `systemctl reload gate.service` (or wait up to 60s for background refresh) | Zero downtime; new handshakes immediately use the renewed pair. |
| OIDC client secret or signed link secret file on disk | `systemctl restart gate.service` | Re-reads `LoadCredential` files. Rotating an OIDC client secret invalidates stored encrypted refresh grants. |

## Firewall management

Listeners with `openFirewall = true` configure `networking.firewall`
automatically:

- Unscoped listeners open TCP (and UDP when `http3 = true`) globally.
- Device-bound listeners open ports strictly on their bound interfaces under
  `networking.firewall.interfaces.<dev>`.

## Upgrades and rollbacks

Because the Gate binary is tied to the NixOS system generation:

- **Rollbacks** (`nixos-rebuild switch --rollback`) restore the exact previous
  Gate binary alongside the services it fronts.
- **Session compatibility:** existing `sessions.redb` entries survive restarts
  whenever the host's OIDC binding (origin, issuer, client ID, claim schema,
  scopes, signing algorithm, callback) is unchanged. Gate automatically migrates
  legacy `sessions_v1` rows into `sessions_v2` on startup.
- **Removed options:** upgrading from older Gate releases that used removed
  timeout or policy option names (such as `connectTimeoutSeconds`,
  `idleTimeoutSeconds`, or `requireAnyGroup`) triggers explicit Nix migration
  assertions pointing to the replacement options.

## See also

- [Command-line interface](/gate/operations/cli/)
- [General settings reference](/gate/reference/general/)
- [Secrets and persistent state](/gate/operations/secrets-and-state/)
