Internal tools such as Prometheus or admin panels often should not be reachable
on public interfaces at all. Gate's `transports` bind sockets directly to a
Linux network interface using `SO_BINDTODEVICE` and open firewall ports only on
that interface.

## Complete NixOS module

Replace `web.example-tailnet.ts.net` with your machine's MagicDNS name. Ensure
the machine has joined the tailnet and HTTPS certificates are enabled in your
Tailscale admin console.

<!-- gate:main -->

### What Gate sets up automatically

- **Interface binding:** `transport = "tailscale"` binds `0.0.0.0:443` and
  `[::]:443` exclusively to the Tailscale TUN interface (`tailscale0`) and
  rebinds automatically if `tailscaled` restarts.
- **Scoped firewall:** `openFirewall = true` opens port `443` only under
  `networking.firewall.interfaces.tailscale0`, not globally.
- **Automatic certificates:** `tls.tailscale = true` sets
  `services.tailscale.permitCertUid = "gate"` and creates
  `gate-tailscale-certs@<host>.{service,timer}` to fetch and renew certificates
  into `/var/lib/gate-tailscale/<host>/` and reload Gate automatically.

## Using Nebula, Yggdrasil, or a custom Linux interface

The same pattern works for other network boundaries:

- **Yggdrasil:** use `transport = "yggdrasil"` (requires a fixed `IfName` in
  `services.yggdrasil.settings`).
- **Nebula:** declare a named transport under
  `services.gate.transports.mesh = { type = "nebula"; network = "corp"; };` and
  reference `transport = "mesh"` on the listener.
- **Custom interface / VLAN:** declare a named `type = "device"` transport with
  `interfaces = [ "eth0.10" ];` and `addresses = [ "0.0.0.0" "::" ];`.

See [Transports and network boundaries](/gate/concepts/transports/) for
details.

## Verify

```bash
sudo nixos-rebuild switch --flake .#web  # Replace web with your host name
pid=$(systemctl show gate.service -p MainPID --value)
sudo /proc/"$pid"/exe status
```

`gate status` should list `web.example-tailnet.ts.net` as loaded and the
Tailscale listener as `active (ifindex ...)`.

## Next step

Require OpenID Connect sign-in and group/claim authorization on an application
in [Protect a dashboard with OIDC](/gate/guides/dashboard/).
