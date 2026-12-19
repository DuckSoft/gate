Use an exact path for a single resource and a prefix for a subtree.

<!-- gate:main -->

`/api/items?page=2` reaches the backend as `/items?page=2`. The segment
prefix skips `/apiary`. An exact `/healthz` skips `/healthz/`.
Choose one [route action](/gate/reference/virtual-hosts/actions/) per
location. See [Routing](/gate/reference/virtual-hosts/routing/) for precedence.

## Prometheus metrics

See [Scrape Gate with Prometheus](/gate/guides/prometheus/) to configure
the collector and verify a scrape on a separate listener.

On the example's loopback host, scrape `http://localhost:8080/metrics`.
The empty set selects the inherited view and defaults to an exact match.
No separate exporter process, port or global enable switch is needed.
Gate records each event once across views, even with access logging off.
Use GET for Prometheus text format 0.0.4 or HEAD to check availability.

A default view includes **every host**. Serve it on a dedicated loopback
listener or protect it with an access policy. Exposing a public view on
any other address requires `metrics.allowAnonymousRemote = true` there.
A wildcard bound to a device still counts as remote.

- `include` selects from `requests`, `latency`, `certificates`, `activity`, `upstreams`,
  `authentication`, `devices` and `http3`. Null includes all applicable families.
- `virtualHosts` selects canonical names before aggregation. With this
  filter only requests, latency and certificates are available. Shared
  listener, upstream and policy data cannot be attributed to a single site.
- `granularity.requests` and `granularity.latency` control the dimensions.
  Choose `global`, `listener`, `host` or `route` in increasing detail. A host
  includes its listener. A route includes both. Requests retain the status
  class. Route labels identify configured literals and regex positions.
- `inheritDefaults = false` skips [shared defaults](/gate/reference/defaults/).
  The built-in view groups request counts by route and latency by host.

The second view at `/metrics/work` shows open connections, in-flight work,
connection reuse, header latency and timeouts. Both paths read the same
counters. Choose one per scrape job to avoid counting the same events twice.
See [Prometheus queries](/gate/operations/logging/#prometheus-queries).

For requests per second by host, query
`sum by (host) (rate(gate_requests_total[5m]))`. Request durations include
streaming and upgrades. Counters reset when Gate restarts.
