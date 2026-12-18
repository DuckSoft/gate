---
title: Certificate renewal
description: Operating ACME, Tailscale, and manual TLS certificate renewals with zero-restart reloads in Gate.
---

Gate never issues or renews certificates itself; instead it validates and
hot-reloads PEM files managed by NixOS ACME, `tailscale cert`, or external
tooling.

## ACME (`tls.useACMEHost`)

When a virtual host sets `tls.useACMEHost = "<certName>"`:

- Gate reads `fullchain.pem` and `key.pem` from
  `security.acme.certs.<certName>.directory`.
- The NixOS module automatically adds `security.acme.certs.<certName>.group` to
  `gate.service`'s `SupplementaryGroups`.

:::note[Optional immediate reload hook]
Gate does **not** automatically set `security.acme.certs.<certName>.reloadServices`.
Renewed ACME certificates are picked up automatically within 60 seconds by
Gate's background refresh loop. To reload immediately upon renewal, add
`reloadServices = [ "gate.service" ];` to your ACME certificate definition:
:::

```nix
# Configuration fragment for immediate ACME reload
{
  security.acme.certs."app.example.net".reloadServices = [ "gate.service" ];
}
```

## Tailscale (`tls.tailscale = true`)

When a virtual host sets `tls.tailscale = true` (requiring a `.ts.net` hostname
and no `serverAliases`), the NixOS module automatically sets up:

- `services.tailscale.permitCertUid = "gate"` so the `gate` user can request
  certificates from `tailscaled`.
- A oneshot unit `gate-tailscale-certs@<host>.service` that runs
  `tailscale cert` into `/var/lib/gate-tailscale/<host>/{fullchain,key}.pem`
  (mode `0700`, `UMask=0077`) and invokes `gate reload-certificates` on
  completion (`ExecStartPost` is prefixed with `-` so it succeeds even if Gate
  is starting up).
- A persistent daily timer `gate-tailscale-certs@<host>.timer` with a 1-hour
  randomized delay.

If `tailscaled` is not yet ready at boot, `gate-tailscale-certs@<host>.service`
retries every minute (`Restart=on-failure`, `RestartSec=1min`,
`StartLimitIntervalSec=0`).

## Manual certificate files (`tls.files`)

For internally issued or externally synced certificates, set
`tls.files = { fullchainFile = "..."; keyFile = "..."; }`:

- Set `readGroup` if the files are owned by another group; Nix adds it to
  `gate.service`'s `SupplementaryGroups`.
- Set `rootsFile` when the certificate chains to a private CA not present in
  `config.security.pki.caBundle` (Gate verifies the leaf against `rootsFile` or
  the system CA bundle on every load).
- Write renewed files atomically (write to a temporary file on the same
  filesystem and `rename(2)`) so Gate never reads a half-written key or chain.

## Triggering and verifying reloads

```bash
# Trigger an immediate reload via systemd
sudo systemctl reload gate.service

# Or invoke the control socket directly
sudo -u gate /run/current-system/sw/bin/gate reload-certificates

# Confirm which hosts currently have valid certificates loaded
sudo -u gate /run/current-system/sw/bin/gate status
```

If a renewed file fails validation (mismatched key, missing SAN, untrusted
chain, or unreadable file), Gate logs a warning and keeps the previously loaded
certificate active. However, if a cached certificate passes its `notAfter`
timestamp before a valid replacement is loaded, Gate refuses handshakes for
that host until a valid certificate is reloaded.

## See also

- [TLS and certificate management](/gate/concepts/tls/)
- [Host TLS reference](/gate/reference/virtual-hosts/tls/)
- [Troubleshooting](/gate/operations/troubleshooting/)
