import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import test from 'node:test';
import { prose, reference, type Manual } from './reference.ts';

const manual: Manual = JSON.parse(readFileSync(process.env.GATE_OPTIONS!, 'utf8'));

test('new component, nested option and list placeholders need no navigation edits', () => {
  const input = structuredClone(manual);
  const key = 'newComponent';
  const section = input.sections.find(s => s.key === 'listeners')!;
  input.sections.push({ ...section, title: 'New component', key, related: [] });
  const loc = [...input.prefix, key, '<name>', 'items', '*', 'value'];
  input.options[loc.join('.')] = { loc, type: 'string', description: 'A new field.' };
  const { roots, destinations } = reference(input);
  assert(roots.some(p => p.key === key));
  assert.equal(destinations.get(loc.join('.')), 'reference/new-component/#itemsvalue');
});

test('route collections share one destination and keep their own matched paths', () => {
  const { pages, destinations } = reference(manual);
  const actions = pages.get('virtualHosts.actions')!;
  assert.deepEqual(actions.paths, [
    'services.gate.virtualHosts.<name>.locations.<name>',
    'services.gate.virtualHosts.<name>.patterns.*',
  ]);
  for (const path of actions.paths) {
    assert.equal(destinations.get(path + '.proxyTo'), actions.slug + '/#proxyto');
  }
  const input = structuredClone(manual);
  input.options[actions.paths[0] + '.proxyTo'].description = 'Changed independently';
  assert.throws(() => reference(input), /Divergent shared field/);
});

test('broken relationships, duplicate sections and orphan fields fail the build', () => {
  const input = structuredClone(manual);
  input.sections.push(input.sections[0]);
  assert.throws(() => reference(input), /Duplicate page/);
  input.sections.pop();
  input.sections[0].related.push('unknown');
  assert.throws(() => reference(input), /Unknown section/);
  input.sections[0].related.pop();
  const loc = [...input.prefix, 'unknown', 'field'];
  input.options[loc.join('.')] = { loc, type: 'string', description: 'Orphan' };
  assert.throws(() => reference(input), /Unassigned option/);
});

test('each checked example appears exactly once', () => {
  const article = manual.introduction;
  assert(prose(article).includes(article.examples.main.trimEnd()));
  for (const description of ['Missing marker', '<!-- gate:unknown -->',
    article.description + '\n<!-- gate:main -->', '```nix\n{}\n```']) {
    assert.throws(() => prose({ ...article, description }), /example/);
  }
});

test('all guides render with checked examples only', () => {
  assert(manual.guides.length > 0, 'Expected at least one guide');
  for (const guide of manual.guides) {
    const rendered = prose(guide);
    for (const source of Object.values(guide.examples)) {
      assert(rendered.includes(source.trimEnd()), 'Missing example in guide ' + guide.slug);
    }
  }
});
