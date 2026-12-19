---
title: Release process
description: Versioning, pre-release checks, tagging, GitHub release publication, and automatic documentation deployment.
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
   (`service`, `login`, `kanidm`, `keycloak`, `tailscale`, `dns01`, `http01`) pass.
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

Each push to `main` runs [Gate manual](https://github.com/peigongdsd/gate/actions/workflows/manual.yml).
The build checks the option reference and example configurations, then builds
the site with `nix build .#docs`. The deployment job publishes that artifact
to [GitHub Pages](https://peigongdsd.github.io/gate/) if the commit is still
at the tip of `main`. The Rust and VM benchmark jobs run separately.

Pull requests produce a downloadable `gate-manual` preview. Only the
deployment job has permission to publish. To retry the current version,
select **Run workflow** on **Gate manual** and choose `main`.

## See also

- [Testing](/gate/contributing/testing/)
- [Benchmarking](/gate/contributing/benchmarking/)
- [Documentation](/gate/contributing/documentation/)
