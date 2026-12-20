Each provider entry represents one registered OpenID Connect client.
Two clients at the same issuer can have different scopes, claim definitions
and session lifetimes.

<!-- gate:main -->

Register the HTTPS host’s public origin followed by `/_gate/oidc/callback`
as a redirect URI. Reference `company` from a
[native policy](/gate/reference/access-policies/oidc/). Keep the client
secret outside the Nix store.

:::tip[Verify provider claims]
Confirm which scopes your client can request and which claims the issuer
actually returns. Test both an allowed account and a denied account after
changing the client or policy.
:::
