Set shared connection timeouts here. A local override changes only the named
field. In this example all pools inherit a 30-second I/O timeout except
`reports`, which can take longer between reads or writes.

<!-- gate:main -->

Use one positive integer of up to eight digits followed by `s`, `m`, `h` or
`d`. Write `90s` for a minute and a half. Choose [listener](/gate/reference/listeners/)
timeouts for idle clients and [upstream](/gate/reference/upstreams/) timeouts
for backend connections. [Session expiry](/gate/reference/oidc/providers/session/)
is independent of both.

## Metrics

Set `services.gate.defaults.metrics` for all [metrics locations](/gate/reference/virtual-hosts/locations/#prometheus-metrics).
Local fields override their inherited values, including entire lists. A view
can skip inheritance with `inheritDefaults = false`. Setting these defaults
alone neither collects metrics nor exposes a URL.
