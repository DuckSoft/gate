import assert from 'node:assert/strict';
import { mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { dirname } from 'node:path';

type Section = { title: string; path: string; source: string; related: string[]; example?: string };
type Value = { _type: string; text: string };
type Field = { loc: string[]; description: string; type: string; default?: Value; example?: Value };
type Manual = { schemaVersion: number; sections: Section[]; options: Record<string, Field> };
const file = process.env.GATE_OPTIONS;
assert(file, 'Set GATE_OPTIONS to the output of nix build --no-link --print-out-paths .#options-json');
const { schemaVersion, options, sections }: Manual = JSON.parse(readFileSync(file, 'utf8'));
assert.equal(schemaVersion, 1);
const root = 'src/content/docs/reference';
const pages = new Map<string, Section>();
const byPath = new Map(sections.map(s => [s.path, s]));
const fields = new Map<Section, Field[]>();
const children = new Map<Section | undefined, Section[]>();

// A name placeholder belongs in the displayed path, never in a URL.
function id(section: Section) {
  return options[section.path].loc.slice(2).filter(x => x !== '<name>').join('.');
}
function slug(section: Section) {
  return 'reference/' + id(section).replaceAll('.', '/').replace(/[A-Z]/g, c => '-' + c.toLowerCase());
}
function link(section: Section) {
  return '[' + section.title + '](/gate/' + slug(section) + '/)';
}
const urls = new Set<string>();
for (const section of sections) {
  assert(options[section.path], 'Unknown section ' + section.path);
  assert(!urls.has(slug(section)), 'Duplicate section ' + slug(section));
  urls.add(slug(section));
  pages.set(id(section), section);
  fields.set(section, []);
}
// Assign each option once, to its nearest documented ancestor.
for (const [path, field] of Object.entries(options)) {
  const parent = sections.filter(s => path.startsWith(s.path + '.'))
    .sort((a, b) => b.path.length - a.path.length)[0];
  const page = byPath.get(path);
  if (page) {
    if (!children.has(parent)) children.set(parent, []);
    children.get(parent)!.push(page);
  } else if (parent) fields.get(parent)!.push(field);
}

function fieldText(field: Field, depth: number) {
  const name = field.loc.slice(depth).join('.');
  const value = field.default;
  const fallback = !value ? '**Required**' : value._type === 'literalMD'
    ? value.text : 'Default `' + value.text + '`';
  const lines = ['### `' + name + '`', '`' + field.type + '` · ' + fallback, field.description];
  if (field.example) lines.push('```nix\n' + field.example.text + '\n```');
  return lines.join('\n\n');
}

rmSync(root, { recursive: true, force: true });
for (const section of sections) {
  const option = options[section.path];
  const parts = ['---\ntitle: ' + JSON.stringify(section.title) + '\n---',
    '`' + section.path + '`', option.description];
  const nested = children.get(section);
  if (nested) parts.push('## Sections', nested.map(s => '- ' + link(s)).join('\n'));
  if (section.example) parts.push('## Example', '```nix\n' + section.example.trimEnd() + '\n```');
  const items = fields.get(section)!;
  items.sort((a, b) => Number(!!a.default) - Number(!!b.default));
  const depth = option.loc.length + Number(items[0]?.loc[option.loc.length] === '<name>');
  if (items.length) parts.push('## Fields', ...items.map(f => fieldText(f, depth)));
  const related = section.related.map(key => {
    const target = pages.get(key);
    assert(target, 'Unknown related section ' + key);
    return link(target);
  });
  assert(/^nix\/[a-z0-9/-]+\.nix$/.test(section.source));
  related.push('[Nix source](https://github.com/peigongdsd/gate/blob/main/' + section.source + ')');
  parts.push('## See also', related.join(' · '));
  const path = 'src/content/docs/' + slug(section) + '/index.md';
  mkdirSync(dirname(path), { recursive: true });
  writeFileSync(path, parts.join('\n\n') + '\n');
}

type Item = { slug: string; label: string } | { label: string; items: Item[] };
function navigation(page: Section): Item {
  const nested = children.get(page);
  if (!nested) return { label: page.title, slug: slug(page) };
  return { label: page.title, items: [
    { label: 'Overview', slug: slug(page) }, ...nested.map(navigation),
  ] };
}
writeFileSync('navigation.json', JSON.stringify(children.get(undefined)!.map(navigation)));
