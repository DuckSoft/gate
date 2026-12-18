This guide imports alongside [Public HTTPS reverse
proxy](/gate/guides/https-reverse-proxy/), reusing its shared `http` and `https`
listeners to add a second virtual host (`files.example.net`) with multi-path
routing, URL rewrites, regex redirects, static files, and expiring download
links.

## NixOS module fragment

Import this module alongside the HTTPS module from the previous guide. Provision
`/run/secrets/downloads-key` outside the Nix store.

<!-- gate:main -->

### How precedence works here

1. **Exact locations** win first: `/healthz` always returns `204`.
2. **Regex `patterns`** run next in list order: `/docs/v2/intro` redirects to
   `/archive/2/intro`; `/downloads/report.pdf` verifies the `md5` and `expires`
   query parameters before serving `/srv/downloads/report.pdf` via `openat2`.
3. **Prefix `locations`** win last by longest segment prefix: `/api/users`
   matches `/api`, `/api/internal/debug` is excluded from `/api` and matches
   `/api/internal` (`404`), and `/apiv2` falls through to `/`.

## Mint and test a signed download link

```bash
expires=$(( $(date +%s) + 3600 ))
path="/downloads/report.pdf"
secret="$(sudo cat /run/secrets/downloads-key)"
sig="$(printf '%s%s%s' "$expires" "$path" "$secret" \
  | openssl dgst -md5 -binary | openssl base64 -A | tr '+/' '-_' | tr -d '=')"

curl -I "https://files.example.net${path}?md5=${sig}&expires=${expires}" # 200 OK
curl -I "https://files.example.net${path}"                               # 403 Forbidden
```

## Next step

Confine internal dashboards to an overlay network instead of the public
internet in [Private services on Tailscale](/gate/guides/tailscale-internal/).
