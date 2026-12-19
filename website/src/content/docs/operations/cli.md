---
title: Command-line interface
description: Subcommands, exit codes, control socket protocol, and environment variables of the compiled Gate binary.
---

The `gate` executable uses a minimal positional interface with **no command-line
flags**. If no subcommand is given, it defaults to `serve`.

## Subcommands

| Subcommand | Purpose | Exit code |
| --- | --- | --- |
| `gate serve` *(default)* | Runs the compiled reverse proxy daemon, binds listeners, notifies systemd when ready, and serves traffic until signaled. | `0` on clean shutdown; `1` on startup, readiness timeout, or unexpected listener failure. |
| `gate describe` | Prints the compiled site digest, listeners, virtual hosts, routing backend (`native` or `table`), and every route without binding sockets or reading secrets. | `0` |
| `gate status` | Queries the running daemon over `$RUNTIME_DIRECTORY/control.sock` and prints loaded TLS host names and device-bound listener states. | `0` on valid status; `1` on socket error or error reply. |
| `gate reload-certificates` | Triggers an immediate synchronous certificate reload in the running daemon over `$RUNTIME_DIRECTORY/control.sock`. | `0` if `ok`; `1` on error. |

An unknown subcommand exits with code `1` and prints
`expected serve, describe, status or reload-certificates`.

### Inspecting a compiled binary (`gate describe`)

The module points the systemd unit at the configured executable in the
store. It does not automatically add `gate` to your shell's `PATH`.
To inspect a build before activation, run `./result/bin/gate describe`
after [building the configured package](/gate/overview/installation/#3-inspect-the-build).

For a running service, use the executable of the current main process.

```sh
pid=$(systemctl show gate.service -p MainPID --value)
sudo /proc/"$pid"/exe describe
sudo /proc/"$pid"/exe status
```

`describe` reads the site compiled into that file, even when invoked
offline. `status` asks the daemon about its current state. It makes no
requests to upstreams.

Read the output from top to bottom.

- `site sha256 <hex>`: SHA-256 digest of the compiled `src/site.rs`.
- Each listener's name, bind addresses, and scope (`any` or bound devices).
- Each virtual host's name, `publicOrigin`, and routing backend (`native` or
  `table <prefixes>`).
- Every compiled route's matcher, path/pattern, action, and access policy
  (`public` or policy name).

Running `gate serve` on the unconfigured flake package (`nix run .#gate`) fails
immediately with `build a configured Gate with the NixOS module`.

### Checking live status (`gate status`)

`gate status` connects to `$RUNTIME_DIRECTORY/control.sock` (default
`/run/gate/control.sock`) with a 30-second read timeout and prints:

- Every virtual host that currently has a validated TLS certificate loaded in
  memory.
- Every device-bound listener interface and its current supervisor state:
  `waiting` (`ENODEV`), `active (ifindex <n>)`, or `retrying (<reason>)`.

The control directory `/run/gate` has mode `0700` and belongs to `gate:gate`.
Run control commands as root or the `gate` user. To request a certificate
reload through systemd, run `sudo systemctl reload gate.service`.

## Environment variables

| Variable | Default | Used by | Meaning |
| --- | --- | --- | --- |
| `RUST_LOG` | `info` | `serve` | `env_logger` filter directive (for example `info,gate::auth=debug`). |
| `NOTIFY_SOCKET` | *(unset)* | `serve` | Systemd `sd_notify` Unix datagram socket (supports `@abstract` and filesystem paths). Skipped if unset. |
| `RUNTIME_DIRECTORY` | `/run/gate` | `serve`, `status`, `reload-certificates` | Directory containing `control.sock`. |
| `CREDENTIALS_DIRECTORY` | *(required when secrets exist)* | `serve` | Systemd credential directory containing `oidc-<name>` and `signed-<name>` secret files. |
| `STATE_DIRECTORY` | *(required when native OIDC is enabled)* | `serve` | Directory containing `sessions.redb`. |
| `SSL_CERT_FILE` | *(system default)* | `serve` | Root CA bundle used by rustls and `reqwest` (set to `config.security.pki.caBundle` by NixOS). |

## See also

- [Deployment and upgrades](/gate/operations/deployment/)
- [Logging and observability](/gate/operations/logging/)
- [Certificate renewal](/gate/operations/certificates/)
