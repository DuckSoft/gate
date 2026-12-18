:::caution[Experimental feature]
Gate's native identity-aware proxy (IAP) is **highly experimental**. Test both
allowed and denied accounts against your identity provider before deploying. If
you already run OAuth2 Proxy or Authelia, see [Delegate sign-in with
forwardAuth](/gate/guides/forward-auth/).
:::

Suppose the dashboard at `app.example.net` should open only for members of the
**auditors** team. Gate can make that decision before the dashboard sees the
request, even if the application has no sign-in support.

## 1. Check what the issuer returns

Register `https://app.example.net/_gate/oidc/callback` on the dashboard client.
For this example, the issuer grants a scope named `teams` and returns a JSON
array in its UserInfo response:

```json
{ "sub": "user-42", "teams": ["engineering", "auditors"] }
```

The issuer chooses these names. Use a field controlled by an administrator.
The scope authorizes the client to request data. The value `auditors` is what
the policy tests.

## 2. Define the client and policy

Import this module alongside your existing [HTTPS reverse
proxy](/gate/guides/https-reverse-proxy/) module. Replace the issuer, client
ID, and secret file path, keeping the secret outside the Nix store:

<!-- gate:claims -->

## 3. Select the policy

Override the host's default `access = "public"` policy (or change it directly
in the module that owns the dashboard):

<!-- gate:access -->

A location with its own `access` policy overrides this default. Review the
[access policy fields](/gate/reference/access-policies/) before deploying.

## 4. Verify both outcomes

After rebuilding, open `https://app.example.net/` in separate browser sessions
with an auditor account and a nonmember account. The auditor reaches the
application; the nonmember sees **403 Forbidden**.

Gate checks the saved claims locally on ordinary requests. A successful
[OIDC renewal](/gate/reference/oidc/providers/session/#refreshenable) replaces
the saved values. Changing a team at the issuer can take time to affect an
existing session.

## Next step

Combine multiple roles, API `401` routes, public health checks, HTTP/3, and
shared callbacks in [Multi-role OIDC, APIs, and shared
callbacks](/gate/guides/multi-role-iap/).
