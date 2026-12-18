Gate matches the normalized path without its query. For application routes
the first applicable rule in this order wins.

1. An [exact location](/gate/reference/virtual-hosts/locations/).
2. The first eligible [pattern](/gate/reference/virtual-hosts/patterns/) in list order.
3. The longest matching literal segment prefix.

With no match Gate returns 404. `excludePrefix` skips a candidate during
selection. Failing the selected route’s access policy ends the request.

## Choosing a representation

Gate emits native Rust branches by default. For a large subtree you can
ask the compiler to emit a transition table with the same match semantics.

```nix
services.gate.virtualHosts.localhost.routing.tablePrefixes = [ "/api" ];
```

`/api` covers `/api` and `/api/items`. A setting of `/ap` misses both.
Use `/` for the entire host. This setting creates no routes. See the
[routing specification](https://github.com/peigongdsd/gate/blob/main/docs/tdfa-spec.md).
