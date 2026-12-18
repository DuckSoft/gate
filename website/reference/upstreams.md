A pool groups the backends that serve the same application. Reference
its name with `proxyTo` in a [route](/gate/reference/virtual-hosts/actions/).

```nix
services.gate.upstreams.dashboard = {
  endpoints = [
    { address = "127.0.0.1"; port = 3000; }
    { address = "127.0.0.1"; port = 3001; }
  ];
  ioTimeout = "2m";
};
```

Gate distributes requests across these endpoints in round-robin order.
The pool inherits the remaining [timeouts](/gate/reference/defaults/).
Set `hostHeader` if the backend expects a specific HTTP host.
