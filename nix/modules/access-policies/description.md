Gate acts as an **identity-aware proxy (IAP)** when it checks who may use
an application before forwarding a request. Choose one backend for each
named policy.

| Backend | Who signs the user in and maintains the session? | Who decides whether to admit a request? |
| --- | --- | --- |
| [Native OIDC](/gate/reference/access-policies/oidc/) | Gate uses your OpenID Connect provider | Gate checks the session and any claim selector locally |
| [Forward authentication](/gate/reference/access-policies/forward-auth/) | An external service such as OAuth2 Proxy | The service answers an HTTP check from Gate on each protected request |

Gate enforces the decision in both cases. Use `public` for anonymous access.
It is a reserved name and needs no policy declaration.

## Apply a policy to a host or route

Here the host requires sign-in. The exact health check stays public.

<!-- gate:main -->

Both literal locations and regex patterns inherit the host’s `access`.
An explicit route policy replaces the whole default, including `passIdentity`.
If the selected policy denies access, Gate ends the request there.

Use HTTPS for protected routes. On one host, all protected routes must
use the same native OIDC client or all use forward authentication. Different
hosts can choose different backends.

## Pass identity to the application

Leave `passIdentity` off if Gate only needs to enforce access. Enable it
when the application can read [Gate’s identity headers](/gate/concepts/iap/authentication-and-authorization/).
Restrict direct access to any backend that trusts those headers.
