---
title: Secrets and persistent state
description: Runtime credentials, filesystem paths, permissions, session database lifecycle, and secret rotation behavior in Gate.
---

Gate reads OIDC client secrets, signed link secrets, upstream credentials, and
TLS private keys at runtime. Pass file paths to the module and keep the contents
outside the Nix store. A file created with `pkgs.writeText` is a store artifact,
even if you only reference it from a protected route.

## Runtime directories and files

| Path | Mode / Owner | Created when | Contents |
| --- | --- | --- | --- |
| `/run/gate/control.sock` | `0700` dir, `gate:gate` | Always (`RuntimeDirectory = "gate"`) | Unix control socket for `gate status` and `gate reload-certificates`. |
| `/var/lib/gate/sessions.redb` | `0700` dir, `gate:gate` | `accessPolicies != {}` (`StateDirectory = "gate"`) | `redb` database storing pending OIDC logins (`logins_v1`), active sessions (`sessions_v2`), and encrypted refresh grants (`oidc_grants_v1`). |
| `/var/lib/gate-tailscale/<host>/` | `0700`, `gate:gate` | `tls.tailscale = true` | `fullchain.pem` and `key.pem` fetched by `gate-tailscale-certs@<host>.service`. |
| `$CREDENTIALS_DIRECTORY/oidc-<name>` | Managed by systemd | Every `oidc.providers.<name>` | OIDC client secret loaded via `LoadCredential`. |
| `$CREDENTIALS_DIRECTORY/signed-<name>` | Managed by systemd | Every `signedLinks.<name>` | Signed link secret loaded via `LoadCredential`. |
| `$CREDENTIALS_DIRECTORY/upcred-<pool>-<cred>` | Managed by systemd | Referenced `upstreams.<name>.credentials.<cred>` | Upstream API key or bearer token loaded via `LoadCredential` (unreferenced credentials are not mounted). |

## Secret path requirements (`privatePath`)

Options such as `oidc.providers.<name>.clientSecretFile`,
`signedLinks.<name>.secretFile`, and `upstreams.<name>.credentials.<cred>.file`
enforce Nix's `privatePath` type:

- Must be an absolute path string.
- Must **not** point into the Nix store and must not carry Nix string context
  (so passing `./secret.txt` or `pkgs.writeText ...` fails evaluation).
- Compatible with secret managers such as `agenix` or `sops-nix` that place
  decrypted files at runtime paths (for example `/run/secrets/gate-oidc`).

Because systemd reads `LoadCredential` as `root` before dropping privileges to
`gate`, the source secret file can remain `0400 root:root`.

## Rotating secrets

### OIDC client secret (`clientSecretFile`)

1. Update the secret file on disk (via your secret manager or deployment tool).
2. Restart Gate: `sudo systemctl restart gate.service` (`reload` only reloads
   TLS certificates).

**Impact on active sessions:** Gate derives the AES-256-GCM key for stored
refresh grants (`oidc_grants_v1`) from the client secret using HKDF-SHA256.
After rotating the client secret, previously encrypted refresh grants can no
longer be decrypted. Active sessions continue working until their current
`valid_until` expires, at which point renewal fails cleanly and prompts users to
sign in again.

### Signed link secret (`secretFile`)

1. Update the secret file on disk.
2. Restart Gate: `sudo systemctl restart gate.service`.

All links minted with the previous secret immediately fail with `403 Forbidden`.

### Upstream credentials (`upstreams.<name>.credentials.<cred>.file`)

1. Update the secret file on disk (up to 4 KiB; Gate strips at most one trailing
   `\n` or `\r\n` and validates UTF-8 and header/query byte rules at startup).
2. Restart Gate: `sudo systemctl restart gate.service`.

## Persistent session database (`sessions.redb`)

- **Local only:** `sessions.redb` is tied to a single Gate node; there is no
  replicated or clustered session store.
- **Automatic cleanup:** Gate's background `gate-session-flush` thread flushes
  batched activity timestamps every 5 seconds and prunes expired logins,
  sessions, and grants every 300 seconds.
- **Resetting sessions:** Stopping `gate.service`, removing
  `/var/lib/gate/sessions.redb`, and starting `gate.service` cleanly signs out
  all native OIDC users and creates a fresh database.
- **Legacy migration:** If an older `sessions_v1` table exists in
  `sessions.redb`, Gate migrates its rows into `sessions_v2` automatically on
  startup (with a 30-minute idle limit and no refresh grant). Gate no longer
  uses SQLite; obsolete SQLite files from much older releases are not read.

## See also

- [Deployment and upgrades](/gate/operations/deployment/)
- [Sessions and renewal](/gate/concepts/iap/sessions/)
- [Identity and session storage internals](/gate/internals/identity-storage/)
