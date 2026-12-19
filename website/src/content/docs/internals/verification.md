---
title: Verifying routing and access policies
description: What Gate checks on each build, how to compare a site's generated OIDC code with Lean, and the scope of the proofs.
---

Suppose `/reports` is public and the pattern `^/reports/([0-9]+)$` requires
the `finance` policy. A request for `/reports/42?format=csv` raises two
questions. Which route wins? Does that route allow this user?

The pattern wins on `/reports/42`. The first capture spans bytes
`[9, 11)`, the digits `42`. If the policy denies access, Gate stops.
The public prefix can win if an exclusion removes the pattern **before**
selection. It cannot rescue a request after a denial.
[The executable examples](https://github.com/peigongdsd/gate/blob/main/verification/Examples.lean)
cover both decisions.

## Check a configured site

From the flake that defines your NixOS machine, replace `web` with the
configuration name and run the following check.

```sh
nix build --no-link -L .#nixosConfigurations.web.config.system.build.gateWithPolicyCheck
```

This builds the configured package without activating it. The normal
`system.build.gate` and `gate.service` keep their usual build dependencies.
The extra target checks **native OIDC policy generation** offline. It needs
neither an issuer connection nor client secrets.

1. Nix gives the checker the named providers, fields and policies. A
   forward-auth policy keeps its position in the table. A login-only
   policy has an explicit entry.
2. Lean independently resolves names into claim slots and renders the
   expected Rust dispatch function, including the default denial case.
3. The build compares the complete `policies.rs` emitted by the Rust
   compiler with that reference, byte for byte. Even a formatting
   difference fails the check.

For example, inserting a new field ahead of `teams` can change the slot
that a group test must read. The comparison can catch a compiler that
keeps using the old slot. It cannot tell whether your issuer actually
returns `teams`. Test that with [a real login](/gate/guides/dashboard/).

## What the checks establish

| Check | Scope |
| --- | --- |
| Configured package tests | Exercise the generated selectors on sample paths for each host and compare matches and capture expansion with a reference implementation. |
| `spec` | Check the Lean definitions and proofs for canonical paths, selection, captures, claims and access decisions. |
| `policy` and `policy-proof` | Run the generated Rust on fixtures, compare with independent evaluators and reject deliberately altered outputs. |
| `gateWithPolicyCheck` | Compare the native policy source for your specific NixOS configuration with the Lean reference. |

The [composition theorem](https://github.com/peigongdsd/gate/blob/main/verification/Proof/Composition.lean)
starts with a bound host on the ordinary routing path. It assumes the
selector agrees with the specification on the winning route and capture
spans. The proof that every generated native, table and mixed selector meets
that assumption is still open. TLS negotiation, ACME challenges, issuer
responses and upstream I/O are outside this model.

## From generated source to execution

Matching source bytes still leaves a question about how that code executes.
The [Aeneas experiment](https://github.com/peigongdsd/gate/blob/main/verification/aeneas/README.md)
translates **one generated Rust module** to Lean and proves agreement for
all policy IDs, provider IDs and snapshots in that example. It assumes
that the subject comparison and claim membership operations return the
specified answers. The experiment runs separately from `nix flake check`.

See the [verification directory](https://github.com/peigongdsd/gate/tree/main/verification)
for the theorem statements and reproduction instructions, or
[Testing](/gate/contributing/testing/) to run individual checks.
