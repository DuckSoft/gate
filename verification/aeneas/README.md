# Proving one generated native predicate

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
