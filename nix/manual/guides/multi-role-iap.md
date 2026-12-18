:::caution[Experimental feature]
Both native OIDC and HTTP/3 are **experimental**. Test allowed, denied, and
unauthenticated API requests against your identity provider before deploying.
:::

This guide extends [Protect a dashboard with OIDC](/gate/guides/dashboard/) to
a full multi-route application:

- `/` requires any signed-in user (`login` policy) and forwards `X-Gate-Issuer`
  and `X-Gate-Subject`.
- `/api` returns `401 Unauthorized` instead of redirecting signed-out clients.
- `/admin` requires an employee who is also in `operators` or `admins`.
- `/healthz` stays `public` and is answered locally with `204`.
- Experimental `http3 = true` is enabled on the HTTPS listener.

## Complete NixOS module

Provision `/run/secrets/cloudflare-dns` and `/run/secrets/dashboard-oidc`
outside the Nix store, and register `https://app.example.net/_gate/oidc/callback`
with your OIDC provider.

<!-- gate:main -->

## Sharing one callback across multiple hosts

When one Gate instance fronts several apps under the same OIDC client, register
a single callback URL (for example `https://login.example.net/oauth2/callback`)
and add `sharedCallback` to the provider:

<!-- gate:callback -->

`login.example.net` must be a configured HTTPS `virtualHost` on the same Gate
instance. Gate keeps the OAuth authorization code server-side in `sessions.redb`
and hands off a single-use ticket back to each application host so cookies stay
strictly host-only. See [Shared callbacks](/gate/concepts/iap/shared-callbacks/).

## Verify

```bash
curl -I https://app.example.net/healthz # 204 No Content (public)
curl -I https://app.example.net/api     # 401 Unauthorized (no login redirect)
```

In a browser, verify that a standard employee can open `/` but receives `403`
on `/admin`, while an operator can open both and sign out via
`https://app.example.net/_gate/oidc/logout`.

## Next step

If you prefer keeping session management in an external service such as OAuth2
Proxy, see [Delegate sign-in with forwardAuth](/gate/guides/forward-auth/).
