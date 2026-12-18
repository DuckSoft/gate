---
title: Configuration structure
description: How services.gate connects listeners, hosts, routes, policies and backend pools.
---

All options live under `services.gate`. Names connect components across
NixOS modules. You can declare the listener once and put each application’s
host and upstream next to its service.

## A complete proxy

This module exposes a dashboard on `http://localhost:8080`. It assumes an
application already listens on `127.0.0.1:3000`.

```nix
{
  services.gate = {
    enable = true;
    listeners.local = {
      addresses = [ "127.0.0.1" ];
      port = 8080;
      protocol = "http";
    };
    virtualHosts.localhost = {
      listeners = [ "local" ];
      publicOrigin = "http://localhost:8080";
      access = "public";
      locations = {
        "/" = { proxyTo = "dashboard"; };
        "/healthz" = { match = "exact"; returnStatus = 204; };
      };
    };
    upstreams.dashboard.endpoints = [
      { address = "127.0.0.1"; port = 3000; }
    ];
  };
}
```

The listener name `local` and pool name `dashboard` are internal references.
The host key `localhost` must match the hostname in the URL.
A 204 from `/healthz` confirms that Gate answered. Test `/` separately to
check the backend.

## Where each decision belongs

| Decision | Options |
| --- | --- |
| Enable the service, grant file access and log requests | [General settings](/gate/reference/general/) |
| Set timeouts across the site | [Defaults](/gate/reference/defaults/) |
| Select an interface and open a port | [Transports](/gate/reference/transports/) and [Listeners](/gate/reference/listeners/) |
| Match a hostname and choose its certificate | [Virtual hosts](/gate/reference/virtual-hosts/) and [Host TLS](/gate/reference/virtual-hosts/tls/) |
| Match a path and choose a response | [Routing](/gate/reference/virtual-hosts/routing/) and [Route actions](/gate/reference/virtual-hosts/actions/) |
| Balance requests across backends | [Upstreams](/gate/reference/upstreams/) |
| Verify an expiring URL | [Signed links](/gate/reference/signed-links/) |
| Register a client and declare identity fields | [OIDC providers](/gate/reference/oidc/providers/) |
| Authorize a request | [Access policies](/gate/reference/access-policies/) |

## Reading the reference

Replace `<name>` with an attribute key. A `*` stands for one list element.
**Required** means the field must be present when you use that object.
For example, a redirect requires a target only when you choose `redirect`.
Snippets on individual pages show fragments to merge into your module.
Types, descriptions and defaults come from the evaluated NixOS options.
