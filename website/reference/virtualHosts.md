The host key is the canonical hostname. Put the scheme and public port
in `publicOrigin`. Here the [local listener](/gate/reference/listeners/)
accepts requests for `localhost` and sends them to the
[dashboard pool](/gate/reference/upstreams/).

```nix
services.gate.virtualHosts.localhost = {
  listeners = [ "local" ];
  publicOrigin = "http://localhost:8080";
  access = "public";
  locations."/".proxyTo = "dashboard";
};
```

Set `access` explicitly. A route inherits the host’s
[policy](/gate/reference/access-policies/) unless it declares its own.
For HTTP and HTTPS on the same host, use an HTTPS origin,
`forceSSL = true;` and one certificate source. Aliases redirect to that
origin. Hostnames and aliases must be unique per listener.
