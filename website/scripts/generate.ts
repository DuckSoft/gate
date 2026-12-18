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
type Item = { slug: string; label: string } | { label: string; items: Item[] };
type Page = { key: string; title: string; source: string; fields: Map<string, Field>; children: Page[] };
const pages = new Map<string, Page>();
const top: Page[] = [];
const destinations = new Map<string, string>();
function keyOf(field: Field) {
  return field.loc.slice(2).filter(x => x !== '<name>' && x !== '*').join('.');
}
const metadata = new Map(sections.map(s => [keyOf(options[s.path]), s]));
assert.equal(metadata.size, sections.length);
const byKey = new Map(Object.values(options).map(f => [keyOf(f), f]));
assert.equal(byKey.size, Object.keys(options).length);

// Editorial order and subdivisions. Component titles and sources come from Nix.
function page(key: string, title?: string, source?: string) {
  const section = metadata.get(key);
  const parent = pages.get(key.split('.').slice(0, -1).join('.'));
  title ??= section?.title;
  source ??= section?.source ?? parent?.source;
  assert(title && source && !pages.has(key), 'Invalid section ' + key);
  const p: Page = { key, title, source, fields: new Map(), children: [] };
  pages.set(key, p);
  (parent?.children ?? top).push(p);
}
page('general', 'General settings', 'nix/module.nix');
page('defaults', 'Defaults', 'nix/timeouts.nix');
page('listeners');
page('transports');
page('virtualHosts');
page('virtualHosts.tls', 'Host TLS');
page('virtualHosts.locations', 'Locations', 'nix/routes.nix');
page('virtualHosts.patterns', 'Patterns', 'nix/routes.nix');
page('virtualHosts.actions', 'Route actions and controls', 'nix/routes.nix');
page('virtualHosts.routing', 'Routing');
page('upstreams');
page('upstreams.endpoints', 'Endpoints');
page('upstreams.tls', 'Upstream TLS');
page('signedLinks');
page('oidc.providers');
page('oidc.providers.claims');
page('oidc.providers.session', 'Sessions');
page('oidc.providers.sharedCallback', 'Shared callback');
page('accessPolicies');
page('accessPolicies.oidc', 'Native OIDC');
page('accessPolicies.oidc.selector', 'Selector grammar', 'nix/claims.nix');
page('accessPolicies.forwardAuth', 'Forward authentication');
for (const key of metadata.keys()) assert(pages.has(key), 'Missing navigation for ' + key);

function link(p: Page) {
  return '[' + p.title + '](/gate/' + slug(p) + '/)';
}
function slug(p: Page) {
  return 'reference/' + p.key.replaceAll('.', '/').replace(/[A-Z]/g, c => '-' + c.toLowerCase());
}

// Every public path has one owner. Coalesce only identical route fields.
for (const [key, field] of byKey) {
  const parts = key.split('.');
  while (parts.length && !pages.has(parts.join('.'))) parts.pop();
  const owner = parts.join('.') || (field.loc.length === 3 ? 'general' : '');
  let p = pages.get(owner);
  assert(p, 'Unassigned option ' + key);
  const name = key === owner ? '' : key.slice(owner === 'general' ? 0 : owner.length + 1);
  if (name && (owner === 'virtualHosts.locations' || owner === 'virtualHosts.patterns')
      && byKey.has('virtualHosts.locations.' + name) && byKey.has('virtualHosts.patterns.' + name)) {
    p = pages.get('virtualHosts.actions')!;
  }
  const existing = p.fields.get(name);
  if (existing) assert.deepEqual({ ...existing, loc: field.loc }, field, 'Divergent route field ' + name);
  p.fields.set(name, field);
  const anchor = name ? '#' + name.toLowerCase().replaceAll('.', '') : '';
  destinations.set(field.loc.join('.'), slug(p) + '/' + anchor);
}

function details(field: Field) {
  const value = field.default;
  const fallback = !value ? '**Required**' : value._type === 'literalMD'
    ? value.text : 'Default `' + value.text.replace(/\n\s*/g, ' ') + '`';
  return '`' + field.type + '` · ' + fallback;
}
function paths(p: Page) {
  if (p.key === 'general') return ['services.gate'];
  if (p.key === 'virtualHosts.actions') return [
    'services.gate.virtualHosts.<name>.locations.<name>', 'services.gate.virtualHosts.<name>.patterns.*',
  ];
  if (p.key === 'accessPolicies.oidc.selector') return [byKey.get('accessPolicies.oidc.allow')!.loc.join('.')];
  const rootField = p.fields.get('');
  if (rootField) return [rootField.loc.join('.')];
  const [name, field] = p.fields.entries().next().value!;
  return [field.loc.slice(0, -name.split('.').length).join('.')];
}

rmSync(root, { recursive: true, force: true });
for (const p of pages.values()) {
  const section = metadata.get(p.key);
  const parts = ['---\ntitle: ' + JSON.stringify(p.title) + '\n---',
    paths(p).map(path => '`' + path + '`').join('\n\n')];
  const option = p.fields.get('');
  if (option) parts.push(option.description, details(option));
  parts.push(readFileSync('reference/' + p.key + '.md', 'utf8').trim());
  if (p.children.length) parts.push('## Sections', p.children.map(s => '- ' + link(s)).join('\n'));
  if (section?.example) parts.push('## Example', '```nix\n' + section.example.trimEnd() + '\n```');
  const items = [...p.fields].filter(([name]) => name);
  if (items.length) parts.push('## Fields');
  for (const [name, field] of items) {
    parts.push('### `' + name + '`', details(field), field.description);
    if (field.example) parts.push('```nix\n' + field.example.text + '\n```');
  }
  const related = (section?.related ?? []).map(key => {
    const target = pages.get(key);
    assert(target, 'Unknown related section ' + key);
    return link(target);
  });
  assert(/^nix\/[a-z0-9/-]+\.nix$/.test(p.source));
  related.push('[Nix source](https://github.com/peigongdsd/gate/blob/main/' + p.source + ')');
  parts.push('## See also', related.join(' · '));
  const path = 'src/content/docs/' + slug(p) + '/index.md';
  mkdirSync(dirname(path), { recursive: true });
  writeFileSync(path, parts.join('\n\n') + '\n');
}

function navigation(p: Page): Item {
  const item = { label: p.title, slug: slug(p) };
  if (!p.children.length) return item;
  return { label: p.title, items: [
    { ...item, label: 'Overview' }, ...p.children.map(navigation),
  ] };
}
writeFileSync('navigation.json', JSON.stringify([
  { label: 'Structure', slug: 'configuration' }, ...top.map(navigation),
]));
writeFileSync('destinations.json', JSON.stringify(Object.fromEntries(destinations)));
