import assert from 'node:assert/strict';
import { mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { dirname } from 'node:path';

import { prose, reference, type Field, type Manual, type Page } from './reference.ts';

const revision = process.env.GATE_REVISION ?? 'main';
assert(/^(main|[0-9a-f]{40})$/.test(revision), 'Invalid source revision');
const file = process.env.GATE_OPTIONS;
assert(file, 'Set GATE_OPTIONS to the output of nix build --no-link --print-out-paths .#options-json');
const manual: Manual = JSON.parse(readFileSync(file, 'utf8'));
const { pages, roots, destinations } = reference(manual);
const root = 'src/content/docs/reference';
type Item = { slug: string; label: string } | { label: string; items: Item[] };

function link(p: Page) {
  return '[' + p.title + '](/gate/' + p.slug + '/)';
}

function details(field: Field) {
  const value = field.default;
  const fallback = !value ? '**Required**' : value._type === 'literalMD'
    ? value.text : 'Default `' + value.text.replace(/\n\s*/g, ' ') + '`';
  return '`' + field.type + '` · ' + fallback;
}

writeFileSync('src/content/docs/configuration.md',
  '---\ntitle: ' + JSON.stringify(manual.introduction.title) + '\n---\n\n' + prose(manual.introduction) + '\n');

const guidesRoot = 'src/content/docs/guides';
rmSync(guidesRoot, { recursive: true, force: true });
mkdirSync(guidesRoot, { recursive: true });
const seenGuides = new Set<string>();
const guideNav: { label: string; slug: string }[] = [];
for (const g of manual.guides) {
  assert(/^[a-z0-9-]+$/.test(g.slug) && !seenGuides.has(g.slug), 'Invalid or duplicate guide ' + g.slug);
  seenGuides.add(g.slug);
  const frontmatter = ['---', 'title: ' + JSON.stringify(g.title)];
  if (g.summary) frontmatter.push('description: ' + JSON.stringify(g.summary));
  frontmatter.push('---');
  writeFileSync(guidesRoot + '/' + g.slug + '.md', frontmatter.join('\n') + '\n\n' + prose(g) + '\n');
  guideNav.push({ label: g.title, slug: 'guides/' + g.slug });
}
writeFileSync('guides.json', JSON.stringify(guideNav));

rmSync(root, { recursive: true, force: true });
for (const p of pages.values()) {
  const parts = ['---\ntitle: ' + JSON.stringify(p.title) + '\n---',
    p.paths.map(path => '`' + path + '`').join('\n\n')];
  const option = p.fields.get('');
  if (option) parts.push(option.description, details(option));
  parts.push(prose(p));
  if (p.children.length) parts.push('## Sections', p.children.map(s => '- ' + link(s)).join('\n'));
  const items = [...p.fields].filter(([name]) => name);
  if (items.length) parts.push('## Fields');
  for (const [name, field] of items) {
    parts.push('### `' + name + '`', details(field), field.description);
    if (field.example) parts.push('```nix\n' + field.example.text + '\n```');
  }
  const related = p.related.map(key => link(pages.get(key)!));
  assert(/^nix\/[a-z0-9/-]+\.nix$/.test(p.source));
  related.push('[Nix source](https://github.com/peigongdsd/gate/blob/' + revision + '/' + p.source + ')');
  parts.push('## See also', related.join(' · '));
  const path = 'src/content/docs/' + p.slug + '/index.md';
  mkdirSync(dirname(path), { recursive: true });
  writeFileSync(path, parts.join('\n\n') + '\n');
}

function navigation(p: Page): Item {
  const item = { label: p.title, slug: p.slug };
  if (!p.children.length) return item;
  return { label: p.title, items: [
    { ...item, label: 'Overview' }, ...p.children.map(navigation),
  ] };
}
writeFileSync('navigation.json', JSON.stringify([
  { label: 'Structure', slug: 'configuration' }, ...roots.map(navigation),
]));
writeFileSync('destinations.json', JSON.stringify(Object.fromEntries(destinations)));
