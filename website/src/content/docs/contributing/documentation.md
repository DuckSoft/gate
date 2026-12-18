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
| Configuration | Generated public NixOS option reference | Evaluated options and `nix/modules/*/manual.nix` |
| Concepts | How Gate behaves and why | `website/src/content/docs/concepts/` |
| Operations | Administering Gate in production on NixOS | `website/src/content/docs/operations/` |
| Internals | How Gate is implemented | `website/src/content/docs/internals/` |
| Contributing | Developing, testing, benchmarking, and releasing Gate | `website/src/content/docs/contributing/` |
| Guides | Progressive practical tutorials | `nix/manual/guides.nix` and `nix/manual/guides/` |

Link to the generated [Configuration](/gate/configuration/) pages instead of
duplicating option tables, types, or defaults in prose.

### Editing the Configuration reference

Edit field descriptions in the component’s Nix option declarations. A
component wraps its collection in `gateLib.section (import ./manual.nix)`.
The manual derives the page key from the option path. Use `children` in
`manual.nix` to organize nested topics and `related` to link other pages.

Write section prose in `description.md`. Each `<!-- gate:main -->` marker
inserts the NixOS module named by `examples.main.file`. Select a supporting
fixture from `nix/manual/fixtures.nix` for partial examples. Gate evaluates
the module and renders the site configuration before displaying its source.

After changing Nix metadata, examples or component Markdown, regenerate
`GATE_OPTIONS` and restart the development server. The generated pages
under `website/src/content/docs/reference/` are overwritten on each build.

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
npm ci
npm run dev
```

Every `nix build .#docs` runs `website/scripts/check.ts`, which verifies:

- Pagefind search index (`dist/pagefind/pagefind.js`) is present.
- No Nix store paths leak into rendered HTML.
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
