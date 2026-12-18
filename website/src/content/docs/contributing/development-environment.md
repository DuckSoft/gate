---
title: Development environment
description: Setting up the Nix devShell, Rust workspace crates, formatting, linting, and local NixOS evaluation for Gate.
---

Gate is developed on Linux (`x86_64-linux` and `aarch64-linux`) using Nix
flakes and a two-crate Rust workspace (`gate` and `gate-codegen`).

## Entering the development shell

```bash
nix develop
```

`devShells.default` inherits the native and library build inputs of the `gate`
package (`pkg-config`, `cmake`, `perl`, `zstd`) and adds `cargo`, `rustc`,
`rustfmt`, and `clippy`.

- **Rust edition / MSRV:** 2021 edition, minimum supported Rust version
  **1.95** (`Cargo.toml`).
- **License:** `GPL-3.0-only`.

## Workspace structure

| Path | Role |
| --- | --- |
| `src/` | Runtime reverse proxy binary (`gate`), compiled against `src/site.rs` and `src/fixture.rs`. |
| `gate-codegen/` | Build-time plain DFA and TDFA routing compiler crate. |
| `build.rs` | Invokes `gate-codegen` on `src/site.rs` and `src/fixture.rs` to generate `$OUT_DIR/selectors.rs`. |
| `nix/` | NixOS module (`module.nix`, `modules/*/default.nix`), Rust code generator (`render.nix`, `rust.nix`, `routes.nix`, `claims.nix`, `timeouts.nix`), Crane packaging (`package.nix`), and docs derivations (`options.nix`, `manual.nix`). |
| `tests/` | NixOS VM integration tests, render/build-failure tests, and benchmark harness. |
| `website/` | Astro Starlight documentation site. |

## Everyday local commands

```bash
# Format check and lint
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D clippy::all

# Fast unit and routing-compiler tests
cargo test --locked --workspace

# Build the default (unconfigured) package
nix build .#gate

# Inspect an example NixOS site's generated Rust source
nix build .#checks.x86_64-linux.examples
```

Note that `src/site.rs` in the repository contains an empty default site
(`SITE.listeners = &[]`), so running `cargo run -- serve` fails intentionally
with `build a configured Gate with the NixOS module`. Use `cargo run -- describe`
to inspect the default site, or build a NixOS configuration / VM check to run
`gate serve`.

## See also

- [Testing](/gate/contributing/testing/)
- [Benchmarking](/gate/contributing/benchmarking/)
- [Documentation](/gate/contributing/documentation/)
