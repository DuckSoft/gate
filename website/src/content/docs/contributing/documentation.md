---
title: Documentation
description: Editorial structure, building the Starlight manual with Nix, regenerating option references, and verifying links and math rendering.
---

Gate's documentation website uses Astro Starlight (`website/`) and is built
reproducibly with `nix build .#docs` (`nix/manual.nix`).

## Section boundaries

Keep each section focused on one reader goal:

| Section | Purpose | Location |
| --- | --- | --- |
| Overview | What Gate is, compatibility, and installation | `website/src/content/docs/overview/` |
| Configuration | Generated public NixOS option reference (`144` options) | Generated from `nix/options.nix` + `website/reference/*.md` |
| Concepts | How Gate behaves and why | `website/src/content/docs/concepts/` |
| Operations | Administering Gate in production on NixOS | `website/src/content/docs/operations/` |
| Internals | How Gate is implemented | `website/src/content/docs/internals/` |
| Contributing | Developing, testing, benchmarking, and releasing Gate | `website/src/content/docs/contributing/` |
| Guides | Progressive practical tutorials | `website/src/content/docs/guides/` |

Link to the generated [Configuration](/gate/configuration/) pages instead of
duplicating option tables, types, or defaults in prose.

### Single canonical source for the TDFA specification

The formal TDFA specification lives in `docs/tdfa-spec.md`. At website build
time, `website/scripts/include-docs.ts` transforms `docs/tdfa-spec.md` into
`website/src/content/docs/internals/routing-compiler/tdfa-specification.md`
(adding Starlight frontmatter, converting ` ```math ` blocks to `$$...$$`, and
rewriting relative repository links to GitHub URLs). Edit `docs/tdfa-spec.md`
directly rather than duplicating its contents.

## Building and previewing locally

```bash
# Full reproducible build + link/anchor/search verification
nix build .#docs
```

For interactive editing with live reload:

```bash
export GATE_OPTIONS="$(nix build --no-link --print-out-paths .#options-json)"
export GATE_TDFA_SPEC="$PWD/docs/tdfa-spec.md"
cd website
npm run dev
```

Every `nix build .#docs` runs `website/scripts/check.ts`, which verifies:

- Pagefind search index (`dist/pagefind/pagefind.js`) is present.
- No `/nix/store/` paths leak into rendered HTML.
- Every internal link and `#anchor` resolves under the `/gate/` base path.
- Every public NixOS option in `options-json` has a rendered destination and
  heading anchor.

## Updating the Markdown option reference (`docs/options.md`)

Whenever you change a NixOS option description, type, or default, regenerate
the checked-in CommonMark reference so `nix build .#checks.<system>.options`
passes:

```bash
nix build --no-link --print-out-paths .#options
cp "$(nix build --no-link --print-out-paths .#options)" docs/options.md
```

## Updating website npm dependencies

If you add or update a package in `website/package.json` (for example, math
rendering plugins), update `website/package-lock.json` and refresh
`npmDepsHash` in `nix/manual.nix` so `nix build .#docs` remains reproducible.

## See also

- [Testing](/gate/contributing/testing/)
- [Release process](/gate/contributing/release-process/)
