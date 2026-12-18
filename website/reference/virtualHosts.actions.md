Choose exactly one action per [location](/gate/reference/virtual-hosts/locations/)
or [pattern](/gate/reference/virtual-hosts/patterns/).

| Action | Result |
| --- | --- |
| `proxyTo` | Forward to a named [upstream](/gate/reference/upstreams/). |
| `returnStatus` | Answer locally with a status code. |
| `redirect` | Send the client to another path or a fixed HTTP(S) origin. |
| `file` | Serve a file beneath a configured root on GET or HEAD. |

```nix
services.gate.virtualHosts.localhost.locations = {
  "/docs" = { proxyTo = "dashboard"; };
  "/ready" = { match = "exact"; returnStatus = 204; };
  "/legacy" = { redirect.target = "/docs"; };
  "/manual" = { file = { root = "/srv/docs"; relative = "index.html"; }; };
};
```

## Path and access rules

Only proxy routes can rewrite paths. Choose either `rewritePath` or
`stripPrefix`. **Only literal locations can enable `stripPrefix`.**
Rewrites and redirects preserve the incoming query. Leave `?` and `#` out
of targets. `{path}` includes the leading slash.

A route’s `access` replaces the entire host [policy](/gate/reference/access-policies/).
For API requests, `unauthenticated = "status401";` avoids sending the client
to a login page. A [signed link](/gate/reference/signed-links/) adds a
separate check.
