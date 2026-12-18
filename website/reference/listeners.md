A listener owns the port and protocol. Each [virtual host](/gate/reference/virtual-hosts/)
lists the listeners that may serve it. At least one host must use each listener.

```nix
services.gate.listeners.local = {
  protocol = "http";
  addresses = [ "127.0.0.1" ];
  port = 8080;
};
```

## Choosing the binding

With `transport = "ip"`, supply addresses directly. To restrict a wildcard
address such as `0.0.0.0` to one interface, set `interfaces = [ "enp3s0" ];`.
For a [named transport](/gate/reference/transports/) or a built-in preset,
omit both fields. Overlapping address and port bindings need disjoint
interface sets.

Unscoped IP sockets must be ready at startup. Device-bound sockets normally
retry in the background. Set `requiredForReadiness` on the named transport,
or on the listener for direct IP and preset bindings, to wait for the device.

## HTTPS

Supply a [certificate](/gate/reference/virtual-hosts/tls/) on every HTTPS host.
`redirectPlainHTTP` handles HTTP sent to the TLS port. To upgrade requests
on a separate HTTP listener use the host’s `forceSSL`. HTTP/3 is experimental
and needs UDP as well as TCP.
