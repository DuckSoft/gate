---
title: Gate
description: A reverse proxy compiled from your NixOS configuration.
---

Gate is a reverse proxy for NixOS built on Cloudflare’s Pingora. Declare a site
under `services.gate` and Nix builds a Rust executable for that machine.
The routes, backend pools and access rules travel with the system generation.

## A dashboard on one host

Suppose a dashboard listens on `127.0.0.1:3000`. Its NixOS module can declare
the backend alongside the application. The host module can decide where people
reach it and which paths are public.

```nix
services.gate.virtualHosts.localhost.locations = {
  "/" = { proxyTo = "dashboard"; };
  "/healthz" = { match = "exact"; returnStatus = 204; };
};
```

Gate answers `/healthz` itself. Other paths go to the dashboard. The
[complete configuration](/gate/configuration/) connects these routes to a
listener and a backend. To try Gate without a running application, follow
[Installation](/gate/overview/installation/).

## Where to start

| Question | Reference |
| --- | --- |
| What does Nix compile and what stays on disk? | [Architecture](/gate/overview/architecture/) |
| Which protocols and platforms can I use? | [Compatibility](/gate/overview/compatibility/) |
| Where does an option belong? | [Configuration structure](/gate/configuration/) |
| Can I require sign-in for an app with no OIDC support? | [Access policies](/gate/reference/access-policies/) |

:::caution[Experimental features]
Gate’s identity-aware proxy (IAP) is still under design. Test allowed and
denied requests with your issuer before deploying. HTTP/3 is also experimental.
:::
