Set a default policy on the host. Override it only on routes with different
requirements. `public` allows anonymous access.

<!-- gate:main -->

Choose one backend per policy. Native OIDC evaluates local session claims.
Forward authentication calls an external service on each protected request.
On a single host, native policies must share one client and cannot mix
with forward authentication.

A route override replaces the entire policy, including `passIdentity`.
When an application trusts identity headers, restrict direct access to
its backend. See [Protect a dashboard](/gate/guides/dashboard/).
