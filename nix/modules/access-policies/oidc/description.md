Gate handles sign-in, keeps a session for the application host and decides
whether each request may proceed. Reference a configured
[OIDC client](/gate/reference/oidc/providers/) with `provider`.

These two policies use the same client. You can apply either one to
a whole host or to an individual route.

<!-- gate:main -->

| Policy | Signed-in auditor | Other signed-in user |
| --- | --- | --- |
| [`login`](/gate/reference/access-policies/oidc/login-only/) | Allowed | Allowed |
| [`audit`](/gate/reference/access-policies/oidc/claim-based/) | Allowed | 403 Forbidden |

The only difference is `allow`. Omit it for login-only access. Add a
[selector](/gate/reference/access-policies/oidc/selector/) to test the
current identity. The example assumes the client declares the
[`teams` claim](/gate/reference/oidc/providers/claims/#example).

Both policies use the same [session and renewal rules](/gate/reference/oidc/providers/session/).
A user who opens a stricter route on the same host can reuse that session.
If the user lacks the required claim, Gate returns 403 without starting
another sign-in.
