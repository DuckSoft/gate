Reference a configured [OIDC client](/gate/reference/oidc/providers/) and
apply the policy to an HTTPS host or route. Omit `allow` to accept any
user authenticated by that client.

```nix
services.gate.accessPolicies = {
  login.oidc.provider = "company";
  audit.oidc = {
    provider = "company";
    allow.claim.teams = "auditors";
  };
};
```

With the [teams declaration](/gate/reference/oidc/providers/claims/#example),
an auditor satisfies both policies. A signed-in nonmember passes `login`
and receives 403 on a route protected by `audit`. Gate evaluates the
selector against the current [session](/gate/reference/oidc/providers/session/).
