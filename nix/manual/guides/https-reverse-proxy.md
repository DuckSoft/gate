Building on [Your first local site](/gate/guides/first-site/), this guide
exposes an application listening on `127.0.0.1:3000` at
`https://app.example.net` with automatic ACME certificates and WebSocket
support.

## Complete NixOS module

Replace `app.example.net`, the ACME email, and the DNS provider/credential path
with your own values. Provision `/run/secrets/cloudflare-dns` outside the Nix
store before switching.

<!-- gate:main -->

### What this module configures

- **Listeners & firewall:** `openFirewall = true` opens TCP ports `80` and
  `443` in `networking.firewall`. Gate grants `CAP_NET_BIND_SERVICE`
  automatically because the ports are below 1024.
- **ACME integration:** `tls.enableACME` requests the host and its aliases
  using DNS-01 here. Remove the DNS provider and its credentials to use
  HTTP-01 on the public port 80 listener. For an existing certificate use `tls.useACMEHost` instead.
  Both grant Gate group access and reload the certificate on renewal.
  DNS credentials remain with NixOS ACME.
- **HTTP→HTTPS redirect:** attaching both `http` and `https` listeners with
  `forceSSL = true` redirects plain HTTP `GET`/`HEAD` requests to
  `https://app.example.net`.
- **Modular splitting:** in larger NixOS configs, declare `listeners` once in a
  shared proxy module and declare each app's `upstreams` and `virtualHosts`
  next to its service module.

## Verify

```bash
sudo nixos-rebuild switch --flake .#<host>
sudo -u gate /run/current-system/sw/bin/gate status
curl -I http://app.example.net/          # 301/308 redirect to https://
curl -I https://app.example.net/healthz  # 204 No Content
```

## Next step

Add path rewrites, regex captures, exclusions, and expiring download links in
[Routing, rewrites, and signed downloads](/gate/guides/routing-and-downloads/).
