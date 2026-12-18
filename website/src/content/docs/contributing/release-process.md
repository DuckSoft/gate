---
title: Release process
description: Versioning, pre-release checks, tagging, GitHub release publication, and manual documentation deployment.
---

Gate follows semantic versioning (`vX.Y.Z`) recorded in `Cargo.toml`. Tagging
and publishing releases are currently manual operations; CI verifies tags
automatically.

## Pre-release checklist

1. **Verify version and metadata:** check `version` in `Cargo.toml` and confirm
   `Cargo.lock` is up to date.
2. **Run the full check suite:**
   ```bash
   nix flake check -L --no-update-lock-file --no-write-lock-file
   ```
   Confirm all static checks (`fmt`, `clippy`, `options`, `docs`, `examples`,
   `claims-example`, `render`, `build-failure`) and all KVM VM tests
   (`service`, `login`, `kanidm`, `keycloak`, `tailscale`, `dns01`) pass.
3. **Run benchmarks:** execute `bash tests/benchmark.sh` and compare against
   the previous release baseline to rule out unexpected CPU, latency, or memory
   regressions.
4. **Review breaking or experimental changes:** note any changed NixOS options
   (with removed-option migration guards in place) and highlight experimental
   IAP or HTTP/3 changes clearly in release notes.

## Tagging and publishing

1. Create and push an annotated tag on the release commit:
   ```bash
   git tag -a vX.Y.Z -m "Gate vX.Y.Z"
   git push origin vX.Y.Z
   ```
2. Pushing a tag automatically triggers `.github/workflows/ci.yml` (`tags:
   ["**"]`). Wait for Gate CI to pass on the tagged commit.
3. Publish the GitHub release manually from the tag with release notes
   summarizing user-visible changes, option migrations, and known caveats.

## Documentation site deployment

There is currently no automated GitHub Pages deployment workflow in
`.github/workflows/`:

- Pull requests targeting `website/**` or `nix/**` run `manual.yml` to build
  `.#docs` and attach a downloadable `gate-manual` preview artifact.
- Publishing the built `.#docs` output to the `gh-pages` branch is performed
  manually.

## See also

- [Testing](/gate/contributing/testing/)
- [Benchmarking](/gate/contributing/benchmarking/)
- [Documentation](/gate/contributing/documentation/)
