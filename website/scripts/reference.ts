import assert from 'node:assert/strict';

export type Article = { title: string; description: string; examples: Record<string, string> };
export type Guide = Article & { slug: string; summary?: string };
type Section = Article & {
  key: string; source: string; related: string[]; order: number;
  root?: boolean; shared: string[]; about: string | null;
};
type Value = { _type: string; text: string };
export type Field = { loc: string[]; description: string; type: string; default?: Value; example?: Value };
export type Manual = {
  schemaVersion: number; prefix: string[]; introduction: Article;
  guides: Guide[]; sections: Section[]; options: Record<string, Field>;
};
export type Page = Section & {
  slug: string; paths: string[]; fields: Map<string, Field>; children: Page[];
};

export function prose(article: Article) {
  const examples = new Map(Object.entries(article.examples));
  assert(article.description.trim(), 'Empty description for ' + article.title);
  assert(!/^```nix/m.test(article.description), 'Use a checked example in ' + article.title);
  const result = article.description.replace(/^<!-- gate:([a-zA-Z0-9_-]+) -->$/gm, (_, name) => {
    const source = examples.get(name);
    assert(source, 'Unknown or repeated example ' + name + ' in ' + article.title);
    examples.delete(name);
    return '```nix\n' + source.trimEnd() + '\n```';
  });
  assert(!examples.size, 'Unused example in ' + article.title);
  assert(!result.includes('<!-- gate:'), 'Invalid example marker in ' + article.title);
  return result.trim();
}

// Match option paths by segment. Keep placeholders for display and exported destinations.
export function reference({ schemaVersion, prefix, sections, options }: Manual) {
  assert.equal(schemaVersion, 2);
  const pages = new Map<string, Page>();
  const urls = new Set<string>();
  const roots: Page[] = [];
  const destinations = new Map<string, string>();
  const fields = new Map<string, Field>();
  for (const field of Object.values(options)) {
    assert.deepEqual(field.loc.slice(0, prefix.length), prefix);
    const key = field.loc.slice(prefix.length).filter(x => x !== '<name>' && x !== '*').join('.');
    assert(!fields.has(key), 'Ambiguous option ' + key);
    assert(field.description?.trim(), 'Missing option description for ' + key);
    fields.set(key, field);
  }
  for (const s of sections) {
    assert(/^[a-z][a-zA-Z0-9]*(\.[a-z][a-zA-Z0-9]*)*$/.test(s.key), s.key);
    assert(s.title.trim() && Number.isInteger(s.order), 'Invalid page metadata ' + s.key);
    assert(Number(!!s.root) + Number(!!s.about) + Number(!!s.shared.length) <= 1,
      'Conflicting section roles ' + s.key);
    const slug = 'reference/' + s.key.replaceAll('.', '/').replace(/[A-Z]/g, c => '-' + c.toLowerCase());
    assert(!urls.has(slug), 'Duplicate page ' + slug);
    urls.add(slug);
    pages.set(s.key, { ...s, slug, paths: [], fields: new Map(), children: [] });
  }
  const ordered = [...pages.values()].sort((a, b) => a.order - b.order || a.key.localeCompare(b.key));
  const root = ordered.filter(p => p.root);
  assert.equal(root.length, 1, 'Expected one page for top-level fields');

  function page(key: string) {
    const p = pages.get(key);
    assert(p, 'Unknown section ' + key);
    return p;
  }
  function nearest(key: string) {
    const parts = key.split('.');
    while (parts.length && !pages.has(parts.join('.'))) parts.pop();
    return pages.get(parts.join('.'));
  }
  for (const p of ordered) {
    const parent = nearest(p.key.split('.').slice(0, -1).join('.'));
    (parent?.children ?? roots).push(p);
    p.related.forEach(page);
    if (p.about) {
      const field = fields.get(p.about);
      assert(field, 'Unknown subject ' + p.about);
      p.paths.push(field.loc.join('.'));
    }
    if (p.root) p.paths.push(prefix.join('.'));
  }

  // First assign fields to their nearest enclosing option section.
  for (const [key, field] of fields) {
    const owner = nearest(key) ?? (!key.includes('.') && field.loc.length === prefix.length + 1 ? root[0] : undefined);
    assert(owner && !owner.about && !owner.shared.length, 'Unassigned option ' + key);
    const name = owner.root ? key : key.slice(owner.key.length + 1);
    owner.fields.set(name, field);
    if (!owner.paths.length) {
      const depth = owner.key.split('.').length;
      let i = prefix.length;
      for (let n = 0; n < depth; i++) {
        if (!['<name>', '*'].includes(field.loc[i])) n++;
      }
      owner.paths.push(field.loc.slice(0, i).join('.'));
    }
  }

  function anchor(name: string) {
    return name.toLowerCase().replaceAll('.', '');
  }
  function makeAnchor(counts: Map<string, number>, name: string) {
    if (!name) return '';
    const base = anchor(name);
    const n = counts.get(base) ?? 0;
    counts.set(base, n + 1);
    return n === 0 ? base : `${base}-${n}`;
  }
  function record(field: Field, p: Page, id: string) {
    const path = field.loc.join('.');
    assert(!destinations.has(path), 'Duplicate destination ' + path);
    destinations.set(path, p.slug + '/' + (id ? '#' + id : ''));
  }
  // A shared page owns the intersection of its collections' relative fields.
  for (const p of ordered.filter(p => p.shared.length)) {
    const sources = p.shared.map(page);
    assert(sources.length >= 2 && new Set(sources).size === sources.length, 'Expected distinct sources for ' + p.key);
    for (const source of sources) {
      const child = [...source.fields].find(([name]) => name)?.[1];
      assert(child && source.fields.has(''), 'Expected collection ' + source.key);
      p.paths.push(child.loc.slice(0, source.fields.get('')!.loc.length + 1).join('.'));
    }
    const counts = new Map<string, number>();
    for (const [name, field] of sources[0].fields) {
      if (!name || !sources.every(s => s.fields.has(name))) continue;
      const id = makeAnchor(counts, name);
      for (const s of sources) {
        const other = s.fields.get(name)!;
        assert.deepEqual({ ...field, loc: other.loc }, other, 'Divergent shared field ' + name);
        record(other, p, id);
        s.fields.delete(name);
      }
      p.fields.set(name, field);
    }
    assert(p.fields.size, 'No shared fields for ' + p.key);
  }
  for (const p of ordered) {
    assert(p.paths.length, 'Empty section ' + p.key);
    const counts = new Map<string, number>();
    for (const [name, field] of p.fields) {
      const id = makeAnchor(counts, name);
      if (!p.shared.length) record(field, p, id);
    }
  }
  assert.equal(destinations.size, fields.size);
  return { pages, roots, destinations };
}
