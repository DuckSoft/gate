# Rust extraction with Aeneas

## The production IAP generator

[Gate's build script](../../build.rs) calls [`policy::generate`](../../gate-codegen/src/policy/mod.rs).
It validates the declarations, including the comparison tape, then gives the
original immutable `Client` and `NativeV1` slices to
[`emitter::module`](../../gate-codegen/src/policy/emitter.rs).
The validator can fail the build. It cannot supply the slot numbers, a
simplified expression or any part of the generated Rust source.

The [proof](EmitterProof.lean) quantifies over **all** Nix-valid inputs
in the decision contract. For each successful build in the model it proves

```text
files.policies = UTF8(print(token program))
run(token program, policy ID, provider ID, snapshot)
    = some(reference decision)
```

The equality covers the complete file, including the empty module, the
`Claims` trait and the final denial. The second line includes unknown
IDs, a different provider, login-only rules and the gaps occupied by
forward authentication. The program comes from the independent
[token semantics](../Contract/Predicate.lean). No expected source file
or per-configuration certificate is an input to the proof.

| Part | What Lean checks |
| --- | --- |
| [Input conversion](IAP/Marshal.lean) | Construct typed Rust arguments in declaration order, counting all policies before omitting external ones. Check that Rust lengths and IDs fit. Preserve the original n-ary selectors. |
| [Writer](IAP/Writer.lean) | Decode UTF-8 constants and prove the extracted character loop spells every quoted literal correctly. |
| [Lookup](IAP/Lookup.lean) | Prove that both extracted name searches terminate at the first matching index and that every slice read and increment is in range. |
| [Expressions](IAP/Expression.lean) | Resolve groups, subjects and named fields. Preserve order, singleton operators and grouping when `all` and `any` alternate. |
| [Dispatch](IAP/Dispatch.lean) | Generate every arm under its original policy ID with the right provider, then prove equality of the whole module for any representation of the named input. |
| [Composition](EmitterProof.lean) | Connect that module to the two-stage build contract, named claim evidence and the ordinary request decision with the specification's route selector. |

### Reading the theorems

- `policy_module` applies directly to the extracted Rust function. Its
  premise `ABI` relates the raw declarations to the named source. It
  contains no resolved slots or output. The proof establishes successful
  emission even before asking whether rustc will accept the file.
- `accepted_source` uses the typed input conversion, so the caller supplies
  only [`RustAccepted`](../Contract/Rust.lean). The other build steps and
  validation may reject the configuration but cannot substitute a different
  policy file. `named_claims` specializes the result to any verified subject,
  ID token and UserInfo document, and original and current scope grants.
- `iap_correct` proves the predicate clause of
  [`Correct`](../Contract/Compiler.lean) under `RustMatch`. This explicit
  backend assumption says that compiling and including a file in this Rust
  subset implements its token semantics with pure, total claim reads.
  Boolean results are observable. The number and timing of reads are outside
  the contract.

The proof trusts Charon and Aeneas extraction, the correspondence between
Nix evaluation and the typed input conversion, and the small `String`
adapter for UTF-8 iteration, equality, scalar values, appends, decimal
formatting and Unicode escapes. It assumes the build passes the original
inputs and writes the returned source unchanged. The live snapshot reader,
rustc and LLVM remain outside the proof. Resource exhaustion and OIDC
protocol validation are outside this model.

## Parallel assignments in tagged routing

Both the native and packed-table backends call [the same loop](../../gate-codegen/src/tagged/moves.rs)
to omit unchanged registers and emit the other assignments in destination
order. [`lower_correct`](MovesProof.lean) proves that the extracted loop
terminates for every Rust operand slice. It emits distinct, in-range
destinations. Reading every right-hand side from the old bank gives the
specified result for every register, including swaps, clearing a cell
and recording the current position.

`every_path` applies this result to all machines with at most 256
destinations per transfer and old-register indices below 256. All starting
states, register contents, input positions and finite paths are quantified.
The model retains the input graph's transitions and EOF actions. The proof
covers the loop's calls to the tuple writer. The writer itself, control
flow, physical register bounds and integer encoding still need refinement.

## Replay the generator proofs

Use the environment below and run this command from the repository root.

```sh
CHARON_TOOLCHAIN_IS_IN_PATH=1 ./verification/aeneas/emitter.sh
```

The script extracts the production generator and the register loop
from the working tree into a fresh temporary directory. It needs no site
fixture. It rejects incomplete translations, builds the Lean modules with
warnings as errors and audits the named results for unexpected axioms.
See the [decision contract](../Contract/README.md) for the remaining work.

## One generated native predicate

[The example site](site.nix) puts a forward-authentication policy at index 0,
a finance policy at index 1 and login-only at index 2. For the finance policy,
the authenticated user must be in `ops` or have subject `owner`, and must have
`department = finance`. Only provider 0 is bound.

[Replay](replay.sh) takes `example/policies.rs` from Gate's Nix policy check.
Charon extracts the Rust program and Aeneas translates it to `Policies.lean`.
[The proof](Proof.lean) imports that translation. It does not keep a handwritten
copy of the Rust function.

- `translated_decide` relates the translated function to the [match program](../Native.lean)
  for every policy ID, provider ID and snapshot, including unknown IDs.
- `translated_named` specializes the general correspondence theorem to show
  agreement with the original named condition for a correctly bound session.

The `Reads` assumptions describe two total operations. Subject comparison
must return exact equality. A membership lookup must return whether the
slot contains the value. The live [snapshot adapter](../../src/policy.rs)
implements these operations on borrowed data. Its string and collection
operations remain trusted. The example also assumes the fidelity of Charon
and Aeneas. It does not verify rustc or prove that another generated file
has the same properties.

## Reproduce on x86-64 Linux

The experiment is optional and separate from `nix flake check`. The tested
[Aeneas release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.19-ab0f217)
uses Lean 4.36.0. The repository's regular check uses Lean 4.35.0. Use
the matching release tools and the backend's locked Lean dependencies.

1. Put `aeneas`, `charon` and `charon-driver` from that release on `PATH`.
   Charon reported version `0.1.343` at `bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9`.
   Use the release's Rust toolchain (`nightly-2026-11-25` with `rustc-dev`,
   `rust-src` and `llvm-tools`).
2. Set `AENEAS_LEAN` to the absolute path of its `backends/lean` directory.
   Make sure `lake env lean` there can import `Aeneas`, including its
   Mathlib dependencies. Use the matching `lean` and `lake` on `PATH`.
3. From Gate's root, run the following with that nightly `rustc` already
   selected and its libraries on the loader path.

```sh
CHARON_TOOLCHAIN_IS_IN_PATH=1 ./verification/aeneas/replay.sh
```

The script builds the fixture, translates in a temporary directory,
recompiles the relevant Gate modules with the backend’s Lean version and
checks the axiom reports of both theorems. The script expects only
`propext`, `Quot.sound` and `Classical.choice`. A change to the example's
behavior must also change the named specification or the proof will fail.
