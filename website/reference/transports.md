Define the network binding once and reference it from one or more
[listeners](/gate/reference/listeners/). Gate binds sockets to existing
devices. The corresponding network services bring the devices up.
Local processes may also reach an address on a bound interface. Use an
[access policy](/gate/reference/access-policies/) when user identity matters.

## Device

```nix
services.gate.transports.private = {
  type = "device";
  interfaces = [ "wg0" ];
  addresses = [ "0.0.0.0" ];
};
services.gate.listeners.internal = {
  transport = "private";
  protocol = "http";
  port = 8080;
  openFirewall = true;
};
```

Gate binds each address on every listed device. Here the module opens TCP
port 8080 on `wg0`. With a named transport set `requiredForReadiness` on
the transport itself.

## Tailscale

Use `transport = "tailscale";` directly on a listener or name a profile
with `type = "tailscale";`. Enable `services.tailscale` and use its kernel
`interfaceName` without a `--tun` override. Gate supplies `0.0.0.0` and `::`.
A [Tailscale certificate](/gate/reference/virtual-hosts/tls/) is optional.

## Nebula

```nix
services.gate.transports = {
  lab.type = "nebula";
  work = { type = "nebula"; network = "office"; };
};
services.gate.listeners.labWeb = {
  transport = "lab";
  protocol = "http";
  port = 8080;
};
```

`lab` selects `services.nebula.networks.lab` by name. `work` selects
`services.nebula.networks.office`. Each network must be enabled with a
fixed TUN device. Gate uses `settings.tun.dev` when set, otherwise
`tun.device`. Addresses default to `0.0.0.0` and can be overridden.
Always reference a profile by name for Nebula.

## Yggdrasil

Enable `services.yggdrasil` and set `services.yggdrasil.settings.IfName`
to a fixed device such as `ygg0`. Gate rejects `auto` and `none`.
Use `transport = "yggdrasil";` on the listener or `type = "yggdrasil";`
in a profile. Gate supplies the IPv6 wildcard `::`.
