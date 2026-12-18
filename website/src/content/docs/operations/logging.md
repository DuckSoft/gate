---
title: Logging and observability
description: Configuring RUST_LOG and accessLog, reading journald output, inspecting daemon state with gate status, and current observability boundaries.
---

Gate writes structured log lines to `stderr` using Rust's `log` and `env_logger`
crates, which systemd captures in the journal for `gate.service`.

## Log levels and `RUST_LOG`

By default, Gate initializes `env_logger` with the filter `"info"`. Override it
per module or target via systemd environment configuration:

```nix
# Configuration fragment for verbose auth debugging
{
  systemd.services.gate.environment.RUST_LOG = "info,gate::auth=debug";
}
```

### Log targets

| Target | Level | What is logged |
| --- | --- | --- |
| `gate::access` | `info` | One line per completed request when `services.gate.accessLog = true`. |
| `gate::auth` | `info`, `warn`, `debug` | OIDC and forward-auth outcomes (`host=... stage=... outcome=rejected\|unavailable`, `provider=... stage=... outcome=failed`), plus `debug`-level claim extraction mismatches. |
| `gate::device` / runtime | `info`, `warn`, `error` | Device-bound listener state transitions (`waiting`, `active`, `retrying`), certificate refresh warnings, `openat2` availability warnings, HTTP/3 connection close (`debug`) and panics (`error`), and fatal listener exits. |

## Access logging (`services.gate.accessLog`)

When `services.gate.accessLog = true`, Gate emits one line per request on
completion:

```text
listener=public host=app.example.net route=/api status=200
```

If a request failed before binding a host or selecting a route, the missing
field is logged as `-`.

:::note[Privacy by design]
Access logs intentionally omit raw request paths, query strings, OIDC
authorization codes, tickets, and signed link parameters so sensitive URL
material does not leak into logs.
:::

## Inspecting logs with `journalctl`

```bash
# Follow Gate logs live
journalctl -u gate.service -f

# Inspect only warnings and errors since last boot
journalctl -u gate.service -b -p warning

# Inspect Tailscale certificate renewal units (if tls.tailscale is enabled)
journalctl -u 'gate-tailscale-certs@*' -n 50
```

## Live health inspection

Use `gate status` to verify live certificate loading and device-bound listener
states without restarting the daemon:

```bash
sudo -u gate /run/current-system/sw/bin/gate status
```

To verify that `gate.service` is ready and listening on its expected sockets:

```bash
systemctl status gate.service
ss -tulpn | grep gate
```

## Observability boundaries

Gate does **not** currently expose a Prometheus metrics endpoint or
OpenTelemetry tracing exporter. Operational monitoring relies on:

- Systemd unit state (`Type=notify` readiness and `Restart=on-failure` health).
- Journald logs (`gate::access`, `gate::auth`, warnings/errors).
- `gate status` over `/run/gate/control.sock`.
- External HTTP health checks against a local `returnStatus = 204` route.

## See also

- [Command-line interface](/gate/operations/cli/)
- [General settings reference](/gate/reference/general/)
- [Troubleshooting](/gate/operations/troubleshooting/)
