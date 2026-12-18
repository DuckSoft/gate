---
title: Transports and network boundaries
description: How Gate binds listeners to IP addresses and Linux network interfaces, integrates with overlay networks, and manages firewall rules and readiness.
---

Gate separates **where** a socket binds (`transports` and `listeners`) from
**what** it serves (`virtualHosts`). This allows one NixOS host to expose public
HTTPS services on the internet while confining internal dashboards to a
Tailscale, Nebula, Yggdrasil, or VLAN interface—without relying on firewall
rules alone.

## Unscoped vs. device-bound listeners

A listener always uses either an unscoped IP binding or a device-bound binding:

- **Unscoped IP (`transport = "ip"`, default when `interfaces = []`).** Gate
  binds TCP (and UDP when `http3 = true`) sockets directly to the configured IP
  addresses (such as `0.0.0.0`, `::`, or `127.0.0.1`).
- **Device-bound (`SO_BINDTODEVICE`).** When a listener specifies `interfaces`
  or references a named or preset transport, Gate binds its sockets to each
  named Linux network interface using `SO_BINDTODEVICE`. Only traffic arriving on
  that interface can reach the listener, even if the socket binds to wildcard
  addresses `0.0.0.0` or `::`.

Because IPv6 sockets are bound with `IPV6_V6ONLY`, binding both `0.0.0.0` and
`::` on the same port and interface does not conflict.

## Named transports and presets

Instead of repeating interface names and addresses across listeners, declare
reusable boundaries under `services.gate.transports` or use a built-in preset:

| Transport | Configuration | Default bind addresses | Requirements |
| --- | --- | --- | --- |
| `"ip"` (default) | Inline on listener (`addresses`, optional `interfaces`) | Listener `addresses` | Non-empty `addresses` |
| `"tailscale"` (preset or `type = "tailscale"`) | Built-in preset or named transport | `0.0.0.0`, `::` | `services.tailscale.enable = true`; kernel TUN interface (not `userspace-networking`, no `-tun`/`--tun` override in `extraDaemonFlags`) |
| `"yggdrasil"` (preset or `type = "yggdrasil"`) | Built-in preset or named transport | `::` | `services.yggdrasil.enable = true`; fixed `services.yggdrasil.settings.IfName` (not `"none"` or `"auto"`) |
| `type = "nebula"` | Named transport only (`transport = "nebula"` is rejected) | `0.0.0.0` | Enabled `services.nebula.networks.<name>` with TUN enabled and a fixed `tun.device` / `settings.tun.dev` |
| `type = "device"` | Named transport | Configured `addresses` | Non-empty `interfaces` and `addresses` |

When a listener uses a preset (`"tailscale"`, `"yggdrasil"`) or a named
transport, `addresses` and `interfaces` cannot also be set on the listener
itself—the transport is the single source of truth for that network boundary.

```nix
# Configuration fragment: separate public and Tailscale listeners
{
  services.gate.listeners = {
    public = {
      addresses = [ "0.0.0.0" "::" ];
      port = 443;
      protocol = "https";
      openFirewall = true;
    };
    internal = {
      transport = "tailscale";
      port = 443;
      protocol = "https";
      openFirewall = true;
    };
  };
}
```

## Dynamic interface lifecycle and readiness

Overlay network interfaces (such as `tailscale0` or a Nebula TUN device) may
appear after `gate.service` starts, or be recreated when the VPN daemon
restarts.

Gate supervises every device-bound listener in a dedicated async loop:

1. **Interface discovery.** Gate polls the interface index (`if_nametoindex`)
   every second. If the interface does not exist yet (`ENODEV`), the listener
   stays in `waiting` state and retries.
2. **Binding and race protection.** Once the interface exists, Gate binds the
   TCP and UDP sockets with `SO_BINDTODEVICE`, then re-verifies the interface
   index to detect mid-bind recreation races.
3. **Recreation recovery.** While active, Gate checks the interface index every
   second. If the index changes, Gate tears down the old sockets and rebinds to
   the new interface automatically without restarting `gate.service`.

The `requiredForReadiness` option controls how this interacts with systemd
`Type=notify`:

- When `requiredForReadiness = false` (default), `gate.service` reports ready as
  soon as all unscoped listeners are listening and every device-bound listener
  has attempted startup at least once (even if its interface is still waiting).
- When `requiredForReadiness = true` (set on the named transport, or on an
  inline device-bound listener), `gate.service` waits up to 25 seconds for that
  interface to become active before notifying systemd, and exits with status 1
  if the deadline expires.

## Conflict detection and firewall integration

Nix validates all resolved `(port, address family, address/wildcard, interface)`
tuples at evaluation time. Two listeners cannot bind overlapping address/port
combinations on the same interface (or unscoped), and two virtual hosts on the
same listener cannot claim the same hostname or `serverAliases`.

When `openFirewall = true` is set on a listener:

- Unscoped listeners open their TCP port (and UDP port if `http3 = true`)
  globally via `networking.firewall.allowedTCPPorts` / `allowedUDPPorts`.
- Device-bound listeners open those ports **only** on their bound interfaces via
  `networking.firewall.interfaces.<dev>`.

## See also

- [Transports reference](/gate/reference/transports/)
- [Listeners reference](/gate/reference/listeners/)
- [Listener lifecycle internals](/gate/internals/listener-lifecycle/)
