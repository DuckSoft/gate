import assert from 'node:assert/strict';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname } from 'node:path';

const specPath = process.env.GATE_TDFA_SPEC ?? '../docs/tdfa-spec.md';
const raw = readFileSync(specPath, 'utf8');
assert(raw.startsWith('# '), 'Expected top-level H1 heading in ' + specPath);

const body = raw
  // Strip the top H1 so Starlight renders the frontmatter title once.
  .replace(/^# [^\n]+\n+/, '')
  // Convert GitHub ```math fences to $$ display math for remark-math + rehype-katex.
  .replace(/```math\n([\s\S]*?)\n```/g, (_, expr: string) => '$$\n' + expr.trim() + '\n$$')
  // Rewrite repository-relative links so they resolve from GitHub Pages.
  .replace(/\]\(\.\.\/([^)]+)\)/g, '](https://github.com/peigongdsd/gate/blob/main/$1)');

const out = [
  '---',
  'title: Tagged DFA specification',
  'description: Formal specification, correctness proofs, reduction invariants, and finite verification of Gate’s single-pass routing TDFA.',
  '---',
  '',
  body.trimEnd(),
  '',
].join('\n');

const dest = 'src/content/docs/internals/routing-compiler/tdfa-specification.md';
mkdirSync(dirname(dest), { recursive: true });
writeFileSync(dest, out);
