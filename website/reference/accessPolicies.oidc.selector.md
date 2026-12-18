An `allow` selector tests the signed-in user’s [claims](/gate/reference/oidc/providers/claims/).
For example, require membership in the auditors team and a specific
verified subject.

```nix
services.gate.accessPolicies.audit.oidc.allow.all = [
  { claim.teams = "auditors"; }
  { claim.sub = "user-42"; }
];
```

## Syntax

The grammar describes the value after Nix expands dotted attribute paths.
The subject `sub` is always available. A bare string requires `groupsClaim`
on the client.

```text
selector = literal | test | conjunction | disjunction ;
test = "{", "claim", "=", "{", key, "=", literal, ";", "}", ";", "}" ;
key = ? a declared claim name or sub, as a Nix attribute key ? ;
literal = ? nonempty Nix string without control characters ? ;
conjunction = "{", "all", "=", operands, ";", "}" ;
disjunction = "{", "any", "=", operands, ";", "}" ;
operands = "[", selector, { selector }, "]" ;
```

## Evaluation

| Selector | Passes when |
| --- | --- |
| `"ops"` | The configured ID token group array contains `ops`. |
| `{ claim.teams = "ops"; }` | A string equals `ops` or a string list contains `ops`. |
| `{ all = [ a b ]; }` | Both selectors pass. |
| `{ any = [ a b ]; }` | At least one selector passes. |

Comparisons are literal. Missing or malformed values fail the corresponding
test. There is no negation operator, so losing a claim cannot turn a denial
into an approval. Define the selector once. The limit is 16 levels and
256 nodes, counting the root as level one and each operator or test as one node.
