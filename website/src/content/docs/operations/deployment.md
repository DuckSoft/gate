---
title: Deployment and upgrades
description: How Gate builds into a NixOS generation, runs under systemd, handles restarts vs. reloads, and rolls back on upgrades.
---

Because Gate compiles your `services.gate` configuration directly into a
host-specific Rust executable, deployment and upgrades follow the standard
NixOS generation lifecycle.

## Building and inspecting before activation

Run these in your NixOS flake. Substitute your configuration name for
`web`. Each command builds an artifact without switching the host.

```sh
nix build .#nixosConfigurations.web.config.system.build.gateSource -o gate-source
nix build .#nixosConfigurations.web.config.system.build.gate -o gate-bin
./gate-bin/bin/gate describe
```

`gate-source` is the Rust site description. Building it checks Gate's
Nix assertions. The binary build also compiles routes and native policies
and runs the package tests. For an independent comparison of the generated
OIDC code, see [Check a configured site](/gate/internals/verification/#check-a-configured-site).

## Upgrading from v0.5.0

The [v0.5.0 release](https://github.com/peigongdsd/gate/releases/tag/v0.5.0)
predates the examples below. Check the Gate revision in your flake lock.
If you follow `main`, run `nix flake update gate` to update that input,
then inspect the changes before switching.

**Review existing file routes first.** Store-backed roots now default to
`file.preprocess = true`. Nix follows links within the input's dependency
closure. A URL that used to return 404 for a symlink can now serve its
target. Check linked directories as well as individual files. Choose a
smaller public tree if necessary.

- To retain direct reads from a store directory, set `file.preprocess = false`
  and keep an explicit `file.relative`. The directory path must be free of
  symlinks. Runtime directories already use direct reads.
- To disable compression alone, set `file.encodings = [ ];` and keep the
  manifest. Check a known file and a missing one using the
  [static site guide](/gate/guides/static-site/).

**Check certificate ownership.** Keep `tls.useACMEHost` for a certificate
already declared in `security.acme.certs`. Gate now adds itself to the
reload list. Remove duplicate manual entries for Gate and retain other
consumers. To let Gate declare a new certificate instead, see
[ACME](/gate/operations/certificates/#acme).

**Choose integrations independently.** Existing TCP and Unix endpoints
can stay as they are. Use [socket activation](/gate/guides/socket-activation/)
only for a service that accepts a listener from systemd. Metrics stay off
until you declare a [metrics route](/gate/guides/prometheus/).
Existing native OIDC policies keep their Nix syntax.

After switching, compare the first line of `./gate-bin/bin/gate describe`
with the [running executable](/gate/operations/cli/). The site digest
identifies the generated configuration. Different Gate revisions can
share the same digest.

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
