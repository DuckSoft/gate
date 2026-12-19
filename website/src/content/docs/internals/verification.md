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

The [IAP generator proof](https://github.com/peigongdsd/gate/blob/main/verification/aeneas/README.md)
extracts the Rust code that generates `policies.rs`. Starting with named
declarations, Lean checks provider and claim lookup, literal escaping,
expression grouping and the entire match table. For every accepted build
in the model, the printed program's decisions agree with the specification
for every policy ID, provider ID and snapshot. This proof requires no
configuration-specific certificate.

For routing, Lean relates the EOF scan to the priority specification and
proves when pruning a partial match preserves the winner. This depends on
the unpruned NFA recognizing each rule. It checks how native match arms
combine adjacent bytes into ranges and how tagged states project to the
plain DFA. Lean also checks the Rust loops that validate changes of control
state and register layout, and the parallel assignments shared by both
TDFA backends. A successful control-map check preserves the sequence of
register program IDs and the final output on every path. When registers
are removed or shared, a separate proof relates their values throughout
the path.

The [symbolic TDFA proof](https://github.com/peigongdsd/gate/blob/main/verification/TDFA/README.md)
starts from an arbitrary numbered regex program. It proves that keeping
the first thread at each instruction, saving a fallback and emitting
parallel register updates preserves every requested capture from the
reference search. The full compiler theorem remains open. In particular,
the Rust builder and renderers still need to be linked to that machine.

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

The [composition theorem](https://github.com/peigongdsd/gate/blob/main/verification/Proof/Composition.lean)
starts with a bound host on the ordinary routing path. It assumes the
selector agrees with the specification on the winning route and capture
spans. The [TDFA proof](https://github.com/peigongdsd/gate/blob/main/verification/TDFA/README.md)
checks that optimization and code generation preserve the behavior of the
original machine under the decoder's interpretation of the Rust body.
The original machine's agreement with the ordered regex rules and the
decoder's agreement with Rust execution remain open. TLS negotiation,
ACME challenges, issuer responses and upstream I/O are outside this model.

## From generated source to execution

The proof models the typed inputs produced by Nix and trusts the build
glue, standard string operations and extraction tools. To apply the result
to the compiled binary, `RustMatch` assumes that Rust executes the printed
subset as modeled and that the snapshot reader supplies the right answers.
The [Aeneas experiment](https://github.com/peigongdsd/gate/blob/main/verification/aeneas/README.md)
translates **one generated Rust module** to Lean and proves agreement for
all policy IDs, provider IDs and snapshots in that example. It assumes
that the subject comparison and claim membership operations return the
specified answers. The experiment runs separately from `nix flake check`.

See the [verification directory](https://github.com/peigongdsd/gate/tree/main/verification)
for the theorem statements and reproduction instructions, or
[Testing](/gate/contributing/testing/) to run individual checks.
