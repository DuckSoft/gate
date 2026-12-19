Building on [Your first local site](/gate/guides/first-site/), this guide
exposes an application listening on `127.0.0.1:3000` at
`https://app.example.net` with automatic ACME certificates and WebSocket
support.

## Complete NixOS module

Use this module in place of the localhost example. Replace the host,
contact email and backend port. The example uses DNS-01 with Cloudflare.
Provision the token at `/run/secrets/cloudflare-dns` outside the Nix store.

<!-- gate:main -->

## Choose the certificate source

| Deployment | Configuration |
| --- | --- |
| Your DNS provider can answer challenges | Keep `tls.enableACME = true` and set the DNS provider and credential files in `security.acme.defaults` or on the certificate. Only NixOS ACME needs the DNS token. |
| The CA can reach the host on TCP port 80 | Remove `dnsProvider` and `credentialFiles` from this example. Keep the account email, HTTP listener and `forceSSL`. Gate serves HTTP-01 challenges before redirecting ordinary requests. |
| You already manage a certificate | Replace `tls.enableACME` with `tls.useACMEHost = "example.net";` using the name of your existing certificate. Check coverage for the host and every alias. |

Both ACME options grant Gate access to the certificate group and subscribe
`gate.service` to [renewal reloads](/gate/operations/certificates/).
The example opens TCP ports 80 and 443 through `openFirewall`. DNS-01 does
not need port 80, but this site also uses it to redirect HTTP visitors.

## Verify

Use your own NixOS configuration name in place of `web`.

```sh
sudo nixos-rebuild switch --flake .#web
pid=$(systemctl show gate.service -p MainPID --value)
sudo /proc/"$pid"/exe status
curl -I http://app.example.net/          # 308 to HTTPS
curl -I https://app.example.net/healthz  # 204 from Gate
curl -i https://app.example.net/         # Application response
```

The health check still works if the application on port 3000 stops.
Requesting `/` checks the upstream as well. On a larger host, declare
the listeners once and keep each pool and virtual host next to its app.

## Next step

Add path rewrites, regex captures, exclusions, and expiring download links in
[Routing, rewrites, and signed downloads](/gate/guides/routing-and-downloads/).
