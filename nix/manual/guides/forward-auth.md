If you already operate an HTTP authentication service (such as OAuth2 Proxy or
Authelia) or want to avoid Gate's experimental native OIDC stack, use
`forwardAuth` to delegate authentication and authorization per route.

## NixOS module fragment

Import this module alongside [Public HTTPS reverse
proxy](/gate/guides/https-reverse-proxy/). The new host `sso.example.net` shares the
listeners and uses a separate application on `127.0.0.1:3002`. The earlier
dashboard on port 3000 remains public at `app.example.net`. If you intend
to protect that dashboard, replace its public route and remove any other
public paths to the same backend.

This example assumes your auth service listens on
`/run/oauth2-proxy/http.sock`, exposes `/oauth2/auth` for check requests, and
serves `/oauth2/start` on the same host for browser sign-in.

<!-- gate:main -->

### Key details

- **Socket permissions:** ensure the `gate` user can connect to
  `/run/oauth2-proxy/http.sock` (for example by adding the auth service's group
  to `services.gate.supplementaryGroups`).
- **Identity forwarding:** with `passIdentity = true`, Gate reads
  `X-Auth-Request-User` from the `2xx` check response and forwards
  `X-Gate-Issuer: sso` and `X-Gate-Subject: <user>` to `privateDashboard` (returning
  `403` if `X-Auth-Request-User` is missing or empty).
- **No caching:** every protected request makes a live `GET` check (5-second
  timeout), so connecting over a local Unix socket keeps overhead low.

## Verify

```bash
curl -I https://sso.example.net/healthz # 204 No Content
curl -I https://sso.example.net/api     # 401 Unauthorized
curl -I https://sso.example.net/        # 302 redirect to /oauth2/start?rd=...
```

## See also

- [Forward authentication concepts](/gate/concepts/iap/forward-auth/)
- [Forward authentication reference](/gate/reference/access-policies/forward-auth/)
