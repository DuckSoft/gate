Use `oidc.allow` when a valid session alone is insufficient. Here everyone
signed in can open the dashboard, but only auditors can read reports.

<!-- gate:main -->

The [client’s claim declaration](/gate/reference/oidc/providers/claims/#example)
defines `teams` as a list of strings. Gate tests whether that list contains
the exact string `auditors`. A signed-in user with a missing, malformed or
nonmatching list receives 403 on `/reports` and its descendants.

The route selects `audit` in place of `login`. If the host also requires
membership in another team, include that requirement in `audit` using
[`all`](/gate/reference/access-policies/oidc/selector/).

Gate reads saved claims on ordinary requests. A change at the issuer takes
effect when Gate obtains new claims at sign-in or successful renewal.
See [Protect a dashboard](/gate/guides/dashboard/) for a complete walkthrough.
