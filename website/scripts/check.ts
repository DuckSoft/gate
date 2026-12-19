// Exercise the deployed base path, including links emitted by Starlight.
import assert from 'node:assert/strict';
import { existsSync, globSync, readFileSync } from 'node:fs';

const base = new URL('https://peigongdsd.github.io/gate/');
const html = (path: string) => readFileSync(path, 'utf8');
// Escaped HTML in a displayed Nix example can contain literal href="...".
function* links(page: string) {
  for (const [tag] of page.matchAll(/<[A-Za-z][^<>]*>/g)) {
    for (const [, href] of tag.matchAll(/\s(?:href|src)="([^"]+)"/g)) yield href;
  }
}

assert(existsSync('dist/pagefind/pagefind.js'), 'Missing Pagefind search index');
for (const path of globSync('**/index.html', { cwd: 'dist' })) {
  const page = html('dist/' + path);
  assert(!page.includes('class="katex-error"'), path + ' has invalid math');
  const here = new URL(path.replace(/index\.html$/, ''), base);
  assert(!page.includes('/nix/store/'), path);
  for (const href of links(page)) {
    const target = new URL(href, here);
    if (target.origin !== base.origin) continue;
    assert(target.pathname.startsWith(base.pathname), path + ' links outside /gate/ to ' + href);
    let file = 'dist/' + target.pathname.slice(base.pathname.length);
    if (file.endsWith('/')) file += 'index.html';
    assert(existsSync(file), path + ' missing ' + file);
    if (target.hash) {
      const id = decodeURIComponent(target.hash.slice(1));
      assert(html(file).includes('id="' + id + '"'), path + ' broken anchor ' + href);
    }
  }
}
const spec = html('dist/internals/routing-compiler/tdfa-specification/index.html');
assert(spec.includes('class="katex-display"'), 'Missing rendered TDFA equations');
const claims = html('dist/reference/oidc/providers/claims/index.html');
for (const id of ['example', 'source', 'type', 'requiresscopes']) {
  assert(claims.includes('id="' + id + '"'), 'Missing Claims field ' + id);
}

// Check the final HTML, including the anchors Starlight derives from field names.
const { options } = JSON.parse(html(process.env.GATE_OPTIONS!));
const destinations = JSON.parse(html('destinations.json'));
assert.deepEqual(Object.keys(destinations).sort(), Object.keys(options).sort());
for (const key of Object.keys(options)) {
  const [path, anchor] = destinations[key].split('#');
  const page = html('dist/' + path + 'index.html');
  if (anchor) assert(page.includes('id="' + anchor + '"'), 'Missing field ' + key);
}
