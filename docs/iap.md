# Gate as an identity-aware proxy

Suppose everyone who signs in can view a dashboard, but only employees on
the operations or admin team may open `/admin`. The dashboard has no OIDC
support. Gate can handle sign-in and enforce both rules before a request
reaches the app. That makes it an **identity-aware proxy (IAP)**.

[Complete dashboard example](../example-proxy.nix) · [Access policy options](options.md#servicesgateaccesspolicies) · [OIDC client options](options.md#servicesgateoidcproviders) · [Full grammar](#selector-grammar)

## One login, different permissions

With native OpenID Connect (OIDC), the identity provider authenticates the
user. Gate verifies the signed ID token and stores the identity and
configured claims in a local session. On each protected request,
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

## Authorize by other claims

Suppose the issuer puts a single department name in the ID token and a
list of teams in its UserInfo response. To admit members of the finance
department who also belong to the audit team, configure both fields on
the client and refer to them by name in the policy.

```nix
services.gate = {
  oidc.providers.company = {
    issuer = "https://id.example.net";
    clientId = "dashboard";
    clientSecretFile = "/run/secrets/dashboard-oidc";
    scopes = [ "openid" "profile" "teams" ];
    claims = {
      department = {
        source = "idToken";
        type = "string";
        requiresScopes = [ "profile" ];
      };
      teams = {
        source = "userInfo";
        type = "stringList";
        requiresScopes = [ "teams" ];
      };
    };
  };

  accessPolicies.audit.oidc = {
    provider = "company";
    allow.all = [
      { claim.department = "finance"; }
      { claim.teams = "auditors"; }
    ];
  };
};
```

Select this policy with `access = "audit";` on a host or location. A
`string` must equal the literal. A `stringList` must be a JSON array
containing that literal, with every element a string. A missing field,
wrong type or missing scope makes just that test false. A separate
branch of `any` can still admit the user.

The claim name is a literal top-level JSON key. For example,
`claim."org.roles" = "reviewer";` reads the key `org.roles`. Gate reads
only the declared source, even when both responses contain the same key.
Use fields controlled by a trusted administrator. A profile field that
users can edit themselves is unsuitable for granting access.

### Moving a group rule to UserInfo

If the provider supplies `groups` only through UserInfo, remove
`groupsClaim = "groups";` and replace the corresponding bare strings
with named tests. For the dashboard above, keep the existing client
credentials and configure its fields and policy like this.

```nix
services.gate = {
  oidc.providers.company.claims.groups = {
    source = "userInfo";
    type = "stringList";
  };
  accessPolicies.operators.oidc.allow.all = [
    { claim.groups = "employees"; }
    { any = [ { claim.groups = "operators"; } { claim.groups = "admins"; } ]; }
  ];
};
```

Keep the scopes required by your issuer in `scopes`. To check those
dependencies explicitly, add `requiresScopes` to the field. For example,
use `requiresScopes = [ "groups" ];` only if that is the issuer's mapping.

### What to configure at the issuer

Check the client’s claim mappings, output types and scopes. The example
assumes a particular mapping. OIDC defines no universal `groups` scope,
and `profile` alone does not promise `department`.

- `scopes` lists what Gate requests. Optional `requiresScopes` records
  the scopes your provider requires for a field. Nix rejects a missing
  scope or an undeclared claim reference without contacting the issuer.
  Gate checks reported grants when tokens arrive. A scope alone never
  satisfies an access rule.
- `claimsRequest = "auto"` sends the optional OIDC
  [claims parameter](https://openid.net/specs/openid-connect-core-1_0.html#ClaimsParameter)
  for the declared fields when discovery advertises support. Use
  `"always"` to send it without that advertisement or `"never"` to rely
  on provider mappings. The request lists names, including `groupsClaim`,
  without the values used in your rules. Gate omits the parameter when
  there are no declared fields. This setting only affects the sign-in URL.
- For `userInfo`, the issuer must advertise an HTTPS endpoint returning
  JSON. Gate makes one request at sign-in or renewal if at least one
  UserInfo field meets its scope requirements, even with
  `claimsRequest = "never"`. The [UserInfo subject](https://openid.net/specs/openid-connect-core-1_0.html#UserInfoResponse)
  must match the verified ID token. Ordinary route checks stay local.

**The client owns the snapshot.** All policies using that client depend
on a successful exchange. If UserInfo returns a valid object without
`teams`, the audit rule fails and a login-only route still works. If
UserInfo returns a different subject, Gate rejects the entire exchange,
including for login-only routes. See [claim sources and grants](operations.md#claim-sources-and-grants)
for limits and failure handling.

### Two example mappings

**Kanidm.** On the OAuth client, use a [custom claim map](https://kanidm.github.io/kanidm/stable/integrations/oauth2/custom_claims.html)
to give the `auditors` group a value of `review` in `account_role`.
Choose the `array` join strategy. On the Gate client, declare
`claims.account_role = { source = "idToken"; type = "stringList"; };`.
The policy can then use `allow.claim.account_role = "review";`.
Gate never splits a comma-separated string into roles.

**Keycloak.** Add a [Group Membership protocol mapper](https://www.keycloak.org/admin-api/protocol-mappers)
to the client. Set the claim name to `teams`, enable inclusion in
UserInfo and turn off full group paths if names are unique. Declare
`claims.teams = { source = "userInfo"; type = "stringList"; };` and
use `allow.claim.teams = "auditors";`. With full paths enabled, match
the complete value instead, for example `"/finance/auditors"`.
The [Keycloak VM](../tests/keycloak.nix) includes a working realm.

## When does access change?

A new login or successful session renewal replaces all claim values. If an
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
| Who checks each protected request? | Gate checks its local session and compiled claim rule | Gate asks the external service over HTTP |
| What does `passIdentity` forward? | Verified issuer and subject | Policy name and the returned user |

For a new OIDC integration, start with the [native example](../example-proxy.nix).
For an existing external service, see [forward authentication and browser access](operations.md#browser-access).

## Selector grammar

`services.gate.accessPolicies.<name>.oidc.allow` selects which signed-in
users may pass. Omit `allow` to admit anyone authenticated by this client.
Bare strings require `groupsClaim`. This is shorthand for declaring one
ID token `stringList` field. You can also reference that field by name,
but declaring it twice is an error. The verified subject `sub` is always
available and cannot be redefined. Use the subject assigned by this
issuer to this client.

| Selector | Requirement |
| --- | --- |
| `allow.claim.sub = "17af";` | Verified subject equals `17af` |
| `allow.claim.department = "finance";` | The declared string equals `finance` |
| `allow.claim.teams = "auditors";` | The declared array contains `auditors` |
| `allow = "employees";` | Membership in `employees` |
| `allow.any = [ "operators" "admins" ];` | Membership in either group or both |
| `allow.all = [ "employees" "engineering" ];` | Membership in both groups |

### Combining selectors

Nesting determines which requirements apply to everyone. In the dashboard
example, **even admins must be employees**.

```nix
allow.all = [
  "employees"
  { any = [ "operators" "admins" ]; }
];
```

To admit admins independently, put `"admins"` in the outer `any`. Users
who rely on the `operators` group still need to be employees.

```nix
allow.any = [
  "admins"
  { all = [ "employees" "operators" ]; }
];
```

| Session groups | First rule | Second rule |
| --- | --- | --- |
| None | Deny | Deny |
| `employees` | Deny | Deny |
| `operators` | Deny | Deny |
| `admins` | Deny | Allow |
| `employees`, `operators` | Allow | Allow |
| `employees`, `admins` | Allow | Allow |

### Formal grammar

This EBNF describes the value of `allow` after Nix evaluation. For example,
`allow.any = [ "a" "b" ];` and `allow = { any = [ "a" "b" ]; };` produce
the same selector.

```ebnf
selector = literal | test | conjunction | disjunction ;
test = "{", "claim", "=", "{", key, "=", literal, ";", "}", ";", "}" ;
key = ? a declared claim name or sub, as a Nix attribute key ? ;
literal = ? nonempty Nix string without control characters ? ;
conjunction = "{", "all", "=", operands, ";", "}" ;
disjunction = "{", "any", "=", operands, ";", "}" ;
operands = "[", selector, { selector }, "]" ;
```

Each `claim` test contains exactly one key and one string literal. Write
`{ claim.teams = "auditors"; }` as shorthand for
`{ claim = { teams = "auditors"; }; }`. Use `all` or `any` to combine tests.
Each operator needs a nonempty list. Gate rejects `null`, bare lists,
empty lists and unknown operators.

### Evaluation

Let $C(k)$ be the set of strings available for claim $k$. A scalar gives
a singleton, an array gives its elements, and an unavailable field gives
the empty set. Let $h$ denote the configured group field. For a literal
$v$ and a nonempty sequence of selectors $e_1, \ldots, e_n$,

```math
\begin{aligned}
P_C(v) &= (v \in C(h)) \\
P_C(\mathrm{claim}(k,v)) &= (v \in C(k)) \\
P_C(\mathrm{all}(e_1, \ldots, e_n)) &= \bigwedge_{i=1}^{n} P_C(e_i) \\
P_C(\mathrm{any}(e_1, \ldots, e_n)) &= \bigvee_{i=1}^{n} P_C(e_i).
\end{aligned}
```

Membership uses exact, case-sensitive string equality. Order and duplicate
values have no effect.

### Why there is no negation

An issuer can omit a claim. Gate requires positive evidence, so losing
information can never turn a denial into an approval under the same rule.

Formally, every selector is **monotone**. If $C_1(k) \subseteq C_2(k)$ for
every key $k$, then $P_{C_1}(e) \Rightarrow P_{C_2}(e)$. This holds for
each membership test, and both `all` and `any` preserve it under nesting.

### Validation and compilation

Gate accepts up to 16 levels and 256 nodes per selector. The root is
level 1. Each operator and each group or claim test counts as
one node. The first nested example has three levels and five nodes.

Define the entire selector once. Gate rejects competing definitions at
the same Nix priority because concatenating two `any` lists could grant
access to additional users. The [selector compiler](../gate-codegen/src/policy/mod.rs)
generates short-circuiting Rust predicates that run against the local
session.
