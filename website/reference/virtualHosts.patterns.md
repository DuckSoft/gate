Use a list when order matters. Here the first pattern handles numeric IDs
and the second redirects remaining paths under `/old/`.

```nix
services.gate.virtualHosts.localhost.patterns = [
  {
    regex = "^/old/([0-9]+)$";
    proxyTo = "dashboard";
    rewritePath = "/items/$1";
  }
  { regex = "^/old/"; redirect.target = "/archive"; }
];
```

For `/old/42?tab=details` the upstream receives `/items/42?tab=details`.
Capture numbers refer to the winning regex. Use `rewritePath` for
transformations. `stripPrefix` requires a literal location.
See [route actions](/gate/reference/virtual-hosts/actions/) and
[match precedence](/gate/reference/virtual-hosts/routing/).
