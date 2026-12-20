Starting from [your first local site](/gate/guides/first-site/), this guide
keeps your application on port `8080`, exposes Gate's Prometheus endpoint on
port `9191`, and scrapes it from a local Prometheus instance on port `9090`—all
bound to loopback.

## Add a scrape target

Import this module alongside `proxy.nix`. If Prometheus already runs on
the same machine, add the scrape job to its existing configuration and
keep its own address and port.

<!-- gate:main -->

`metrics = { };` inherits the default view and matches exactly
`/metrics`. A separate listener makes it easy to leave scrapes out of
application traffic totals. The target address also supplies the HTTP
host, so the virtual host is named `127.0.0.1`.

:::caution[Who can read the view?]
This public route accepts requests from local processes. By default the
view includes every host served by Gate, even sites protected by OIDC.
Keep the listener on loopback or set an appropriate
[access policy](/gate/reference/access-policies/) for a remote collector.
:::

## Verify both ends

After switching, generate a little traffic and check Gate directly.

```sh
curl -4 -fsS http://localhost:8080/
curl -fsS http://127.0.0.1:9191/metrics | grep '^gate_requests_total'
```

After the first scrape, ask Prometheus whether the job succeeded.

```sh
curl -fsSG http://127.0.0.1:9090/api/v1/query \
  --data-urlencode 'query=up{job="gate"}'
```

Look for a sample value of `"1"`. An empty result can mean the first
scrape is still pending. A value of `"0"` means Prometheus tried and failed.
Check the target's HTTP status and the host and port in `publicOrigin`.

## Count application requests

Run this PromQL query in Prometheus after at least two scrapes.

```text
sum by (host) (rate(gate_requests_total{job="gate",listener!="monitoring"}[5m]))
```

A quiet site can have open connections and no active requests. Compare
`gate_downstream_connections_active` with `gate_requests_in_flight` on
the same listener. One HTTP/2 connection can carry several requests.

See [Prometheus queries](/gate/operations/logging/#prometheus-queries)
for upstream reuse, timeouts and response header latency. To narrow the
view, choose [metric families and granularity](/gate/reference/virtual-hosts/locations/#prometheus-metrics).
