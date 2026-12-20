---
title: Verifying routing and access policies
description: How to check a site's generated routing and OIDC code with Lean and where the proofs end.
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
configuration name. Each command builds a separate package without
activating it. The normal `system.build.gate` and `gate.service` keep
their usual build dependencies.

### Routing with captures

```sh
nix build --no-link -L .#nixosConfigurations.web.config.system.build.gateWithTdfaCheck
```

For each host with a tagged selector, Gate saves its machine before
optimization and reads back its generated function body from `selectors.rs`.
A decoder turns that body into a second machine. Lean checks that the two
machines agree on the winning route and every requested capture endpoint
for paths of any length over the normalized path alphabet.

For example, a selector may switch from native branches to a table halfway
through `/reports/42`. Returning the right route with `2` in place of `42`
would fail the check. A host using the plain DFA appears in the skipped
count. An unknown tagged code template or a failed check stops this build.

### Native OIDC policies

```sh
nix build --no-link -L .#nixosConfigurations.web.config.system.build.gateWithPolicyCheck
```

This target checks **native OIDC policy generation** offline. It needs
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

The [compiler contract](https://github.com/peigongdsd/gate/tree/main/verification/Contract)
starts with the routing and access declarations accepted by the Nix
module. For every successful Rust build, the resulting program must
preserve those decisions. A build error leaves no program to check.
A runtime failure after compilation violates the contract.

The [IAP generator proof](https://github.com/peigongdsd/gate/blob/main/verification/aeneas/IAP/Runtime.lean)
starts with named declarations and follows the extracted Rust generator
through provider and claim lookup, escaping and expression grouping.
Lean reads the resulting `policies.rs` and evaluates it using the
extracted Rust snapshot methods. For every accepted build in the model,
the decision and the sequence of claim reads agree with the specification
for all representable policy IDs, provider IDs and snapshots. For example,
once an `any` branch succeeds, later branches read no claims.

The [routing proofs](https://github.com/peigongdsd/gate/blob/main/verification/aeneas/README.md)
cover rule priority, pruning and the selection of the winner at the end
of a path. The [symbolic TDFA proof](https://github.com/peigongdsd/gate/blob/main/verification/TDFA/README.md)
starts with an arbitrary numbered regex program. It proves that keeping
the first thread at each instruction, saving a fallback and issuing
parallel register updates preserves the captures of the reference search.
Further proofs cover register sharing, early returns and transitions
between native branches and packed tables.

The [combined source theorem](https://github.com/peigongdsd/gate/blob/main/verification/aeneas/Compose/Producer.lean)
connects the policy and selector readers to the same build. It requires
the site metadata to match the declarations and each host compiler call
to supply the construction steps used by the proofs. Under those
conditions, the request for `/reports/42` above reaches the correct
policy with exactly the two captured digits. The theorem quantifies
over all accepted configurations and requests.

**The separate TDFA comparison runs per build.** For any pair of
tagged machines and any certificate that passes the checker, the machines
agree on every normalized path. Changing the configuration produces a new
pair to check. Checking one pair cannot prove the generator preserves
decisions across all successful builds.

| Check | Scope |
| --- | --- |
| Configured package tests | Exercise the generated selectors on sample paths for each host and compare matches and capture expansion with a reference implementation. |
| `spec` | Check the Lean definitions and proofs for canonical paths, selection, captures, claims and access decisions. |
| `decision-contract` (manual) | Check the named input contract, resolution and policy token generation in Lean. |
| [`emitter.sh`](https://github.com/peigongdsd/gate/blob/main/verification/aeneas/emitter.sh) (manual) | Extract the production IAP generator and routing routines, then check the universal proofs. |
| `tdfa-proof` (manual) | Compare native, table and mixed selectors on fixtures and the [downloads example](/gate/guides/routing-and-downloads/). Reject altered code and invalid certificates. |
| `gateWithTdfaCheck` | Check the tagged selectors generated for your specific NixOS configuration. |
| `policy` and `policy-proof` | Run the generated Rust on fixtures, compare with independent evaluators and reject deliberately altered outputs. |
| `gateWithPolicyCheck` | Compare the native policy source for your specific NixOS configuration with the Lean reference. |

## From generated source to execution

**The full production proof is still open.** In particular, the Rust
compiler accepting a generated file establishes that it compiles.
The following [obligations](https://github.com/peigongdsd/gate/blob/main/verification/Contract/README.md#remaining-proof-work)
concern what it does.

1. Show that the Nix module and renderer produce the modeled inputs and
   preserve the order of hosts, routes, clients and policies.
2. Connect the remaining Rust build code to the construction proofs.
   This includes interpreting regex and replacement text and showing
   that the graph builder and emitters supply the required steps.
3. Establish that the compiled program implements the source readers.
   The proof makes the [backend contract](https://github.com/peigongdsd/gate/blob/main/verification/aeneas/Compose/FilesProof.lean)
   explicit and relies on the extraction tools and library models.

The [request specification](https://github.com/peigongdsd/gate/blob/main/verification/Proof/Composition.lean)
starts after host selection and ends with a decision, action and capture
spans. It takes an authenticated session or an authentication outcome as
input. TLS negotiation, ACME challenges, issuer responses, template
expansion and upstream I/O are outside this model.

See the [verification directory](https://github.com/peigongdsd/gate/tree/main/verification)
for the theorem statements and reproduction instructions, or
[Testing](/gate/contributing/testing/) to run individual checks.
