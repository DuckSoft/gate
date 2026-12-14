# Gate as an identity-aware proxy

Suppose everyone who signs in can view a dashboard, but only employees on
the operations or admin team may open `/admin`. The dashboard has no OIDC
support. Gate can handle sign-in and enforce both rules before a request
reaches the app. That makes it an **identity-aware proxy (IAP)**.

[Complete dashboard example](../example-proxy.nix) · [Access policy options](options.md#servicesgateaccesspolicies) · [OIDC client options](options.md#servicesgateoidcproviders)

## One login, different permissions

With native OpenID Connect (OIDC), the identity provider authenticates the
user and supplies their groups in a signed ID token. Gate verifies the
token and stores the identity in a local session. On each protected request,
Gate checks the selected route’s policy against that session.

The [dashboard example](../example-proxy.nix) uses one OIDC client named
`company` and two policies. This excerpt assumes the same client, listener, certificate
and dashboard upstream.

```nix
services.gate = {
  accessPolicies = {
    login.oidc.provider = "company";
    operators.oidc = {
      provider = "company";
      allow.all = [
        "employees"
        { any = [ "operators" "admins" ]; }
      ];
    };
  };

  virtualHosts."app.example.net" = {
    access = "login";
    locations."/".proxyTo = "dashboard";
    locations."/api" = {
      proxyTo = "dashboard";
      unauthenticated = "status401";
    };
    locations."/admin" = {
      proxyTo = "dashboard";
      access = "operators";
    };
    locations."/healthz" = {
      match = "exact";
      access = "public";
      returnStatus = 204;
    };
  };
};
```

| Visitor | Dashboard `/` | API `/api` | Admin page `/admin` |
| --- | --- | --- | --- |
| Signed out, opening a page in a browser | Sign in | 401 | Sign in |
| Signed in, no groups | Allow | Allow | 403 |
| Member of `operators` only | Allow | Allow | 403 |
| Member of `employees` and `admins` | Allow | Allow | Allow |

The exact path `/healthz` is public. Gate answers it directly with 204.
A route inherits the host policy unless it selects another one. An override
**replaces the whole policy**, so include every group the route requires.
If access is denied, Gate never falls back to another route.

## Where the groups come from

Set `oidc.providers.company.groupsClaim` to the top-level claim containing
the group array. Configure the provider to include that claim in ID tokens
for this client. Gate compares strings exactly, including case. A group
name or UUID works if it matches what the provider sends.

Omit `allow` for sign-in alone. Use a string for one group, `any` for
alternatives and `all` for requirements that must hold together. A missing,
empty or malformed group array satisfies no group rule.

Nix compiles the rules without contacting the provider. A group check adds
no network request. Changing a rule requires a new build. Changing who
belongs to a group happens at the provider.

## When does access change?

A new login or successful session renewal replaces the group list. If an
employee loses the `operators` group and has no other qualifying group,
the request that renews their session already gets 403 on `/admin`.
They can still open the dashboard.

Ending a session at the provider does not immediately sign the user out
of Gate. With renewal disabled, the initial identity lasts until local
logout or expiry. Gate checks WebSockets at connection time and again on
reconnect. See [session renewal](operations.md#session-renewal) for the
timeouts, refresh requirements and behavior during provider outages.

## Does the application need to know who signed in?

Leave `passIdentity` off if the app only needs Gate to control access.
The complete example enables it on both policies so the app can identify
the user by the pair `X-Gate-Issuer` and `X-Gate-Subject`. Restrict direct
access to the backend so only Gate can supply trusted identity headers.
The app still owns decisions such as which records a user may edit.

## Can I keep OAuth2 Proxy?

Yes. Choose one backend per policy. On a given host, use a single native
OIDC client across protected routes or delegate checks to external services.

| Question | `oidc` | `forwardAuth` |
| --- | --- | --- |
| Who manages sign-in and sessions? | Gate | An external service such as OAuth2 Proxy |
| Who checks each protected request? | Gate checks its local session and compiled group rule | Gate asks the external service over HTTP |
| What does `passIdentity` forward? | Verified issuer and subject | Policy name and the returned user |

For a new OIDC integration, start with the [native example](../example-proxy.nix).
For an existing external service, see [forward authentication and browser access](operations.md#browser-access).
