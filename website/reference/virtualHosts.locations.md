Use an exact path for a single resource and a prefix for a subtree.

```nix
services.gate.virtualHosts.localhost.locations = {
  "/healthz" = { match = "exact"; returnStatus = 204; };
  "/api" = { proxyTo = "dashboard"; stripPrefix = true; };
};
```

`/api/items?page=2` reaches the backend as `/items?page=2`. The segment
prefix skips `/apiary`. An exact `/healthz` skips `/healthz/`.
Choose one [route action](/gate/reference/virtual-hosts/actions/) per
location. See [Routing](/gate/reference/virtual-hosts/routing/) for precedence.
