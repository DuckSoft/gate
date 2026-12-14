# Gate as an identity-aware proxy

Suppose everyone who signs in can view a dashboard, but only employees on
the operations or admin team may open `/admin`. The dashboard has no OIDC
support. Gate can handle sign-in and enforce both rules before a request
reaches the app. That makes it an **identity-aware proxy (IAP)**.

[Complete dashboard example](../example-proxy.nix) · [Access policy options](options.md#servicesgateaccesspolicies) · [OIDC client options](options.md#servicesgateoidcproviders) · [Full grammar](#group-selector-grammar)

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

## Group selector grammar

`services.gate.accessPolicies.<name>.oidc.allow` selects which signed-in
users may pass. Omit `allow` to admit anyone authenticated by this client.
If you supply a selector, configure `groupsClaim` on the client.

| Selector | Requirement |
| --- | --- |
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
selector = group | conjunction | disjunction ;
group = ? nonempty Nix string without control characters ? ;
conjunction = "{", "all", "=", operands, ";", "}" ;
disjunction = "{", "any", "=", operands, ";", "}" ;
operands = "[", selector, { selector }, "]" ;
```

Each compound selector has exactly one key and at least one operand.
Gate rejects `null`, bare lists, empty lists and unknown operators.

### Evaluation

Let $G$ be the set of group identifiers in the authenticated session.
Let $P_G(e)$ mean that selector $e$ admits the user. For a group identifier
$g$ and a nonempty sequence of selectors $e_1, \ldots, e_n$,

$$
\begin{aligned}
P_G(g) &= (g \in G) \\
P_G(\operatorname{all}(e_1, \ldots, e_n)) &= \bigwedge_{i=1}^{n} P_G(e_i) \\
P_G(\operatorname{any}(e_1, \ldots, e_n)) &= \bigvee_{i=1}^{n} P_G(e_i).
\end{aligned}
$$

Membership uses exact, case-sensitive string equality. Order and duplicate
memberships have no effect. A missing, empty or malformed group array gives
$G = \varnothing$.

### Why there is no negation

An identity provider may omit a group from a token. Gate requires positive
evidence of membership. Losing information can never turn a denial into
an approval under the same rule.

Formally, every selector is **monotone**. If $G_1 \subseteq G_2$, then
$P_{G_1}(e) \Rightarrow P_{G_2}(e)$. This holds for a single membership
test, and both `all` and `any` preserve the property under nesting.

### Validation and compilation

Gate accepts up to 16 levels and 256 nodes per selector. The root is
level 1. Each operator and each occurrence of a group string counts as
one node. The first nested example has three levels and five nodes.

Define the entire selector once. Gate rejects competing definitions at
the same Nix priority because concatenating two `any` lists could grant
access to additional users. The [selector compiler](../nix/groups.nix)
generates short-circuiting Rust predicates that run against the local
session.
