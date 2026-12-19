---
title: Authorization expressions
description: How Gate's OIDC allow selector grammar is validated in Nix, compiled into Rust predicates, and evaluated monotonically against session claims.
---

Native OIDC access policies authorize requests using an optional `allow`
expression under `services.gate.accessPolicies.<name>.oidc.allow`. Nix validates
the expression and passes named conditions to the Rust compiler on the build
host. At request time Gate checks the authenticated session locally.

## Selector grammar

| Form | Meaning | Example |
| --- | --- | --- |
| Omitted `allow` | Any authenticated user on the provider | *(do not set `allow`)* |
| `"<group>"` | Shorthand for membership in `provider.groupsClaim` | `"admins"` |
| `{ claim.<name> = "<value>"; }` | Exact match on `"sub"` or a declared claim | `{ claim.department = "finance"; }` |
| `{ all = [ ... ]; }` | Conjunction: every nested selector must match | `{ all = [ "staff" { claim.env = "prod"; } ]; }` |
| `{ any = [ ... ]; }` | Disjunction: at least one nested selector must match | `{ any = [ "admins" { claim.sub = "alice"; } ]; }` |

### Validation rules and limits

Nix enforces the following constraints eagerly during evaluation:

- **No explicit `null` or empty lists:** setting `allow = null`, `all = []`, or
  `any = []` fails evaluation.
- **No bare lists:** write `{ any = [ "a" "b" ]; }` or `{ all = [ "a" "b" ]; }`
  explicitly.
- **Valid claim references:** bare strings require `provider.groupsClaim != ""`.
  `claim.<name>` requires `<name>` to be `"sub"`, `provider.groupsClaim`, or a
  key declared in `provider.claims`.
- **String values:** claim names and values must be non-empty strings containing
  no ASCII control characters.
- **Structural bounds:** maximum nesting depth of **16** (root = 1) and maximum
  total size of **256** nodes (operators plus leaves).
- **Atomic merging:** `allow` uses `lib.mergeOneOption`. Defining `allow` in two
  different NixOS modules at the same priority fails evaluation instead of
  silently concatenating lists.

```nix
# Configuration fragment for services.gate.accessPolicies
{
  finance-ops.oidc = {
    provider = "corp";
    allow = {
      all = [
        "finance"
        {
          any = [
            { claim.role = "approver"; }
            { claim.sub = "svc-audit"; }
          ];
        }
      ];
    };
  };
}
```

## Compilation and evaluation semantics

For the example above, the `corp` client must declare a group claim
and a `role` field. The compiler resolves both names against that client's
claim schema. The subject comes directly from the verified session.

| Session | Decision | Reason |
| --- | --- | --- |
| `finance` member with role `approver` | Allow | The first branch of `any` succeeds. |
| `finance` member with subject `svc-audit` and no role | Allow | The subject matches the second branch. |
| Subject `svc-audit` outside `finance` | Deny | The outer `all` fails before Gate checks the subject. |
| `finance` member with role `Approver` and a different subject | Deny | String comparisons are case-sensitive. |

The generated code dispatches on both policy and provider. An unexpected
pair denies access, even for login-only policies. See
[Verifying routing and access policies](/gate/internals/verification/)
to check the generated code for your own site.

## Monotonicity and missing claims

Gate intentionally omits negation (`not`) from the selector grammar. Every
expression is **monotone**:

- Missing, ungranted, or malformed claims produce an empty slot `[]`, so any
  leaf testing that claim evaluates to `false`.
- Absence of a claim can therefore **never** grant access—it can only fail to
  satisfy a branch.
- Within an `any`, a missing claim in one branch simply evaluates to `false` and
  allows other branches to be checked.

## Effect of policy changes on existing sessions

Existing sessions are bound to the provider's claim schema hash (claim names,
sources, types, and `requiresScopes`), **not** to individual `allow`
expressions.

- Changing an `allow` rule (for example, adding or removing a group) takes
  effect immediately after rebuilding and restarting `gate.service`, while
  existing valid sessions remain signed in and are re-evaluated against the new
  predicate on their next request.
- Changing `provider.claims`, `groupsClaim`, `scopes`, `signingAlgorithm`, or
  `sharedCallback` changes the session binding and invalidates existing
  sessions.

## See also

- [Selector grammar reference](/gate/reference/access-policies/oidc/selector/)
- [Scopes and claims](/gate/concepts/iap/scopes-and-claims/)
- [Sessions and renewal](/gate/concepts/iap/sessions/)
