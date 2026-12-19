Choose exactly one action per [location](/gate/reference/virtual-hosts/locations/)
or [pattern](/gate/reference/virtual-hosts/patterns/).

| Action | Result |
| --- | --- |
| `proxyTo` | Forward to a named [upstream](/gate/reference/upstreams/). |
| `returnStatus` | Answer locally with a status code. |
| `redirect` | Send the client to another path or a fixed HTTP(S) origin. |
| `file` | Serve a Nix input or a file from a runtime directory on GET or HEAD. |
| `metrics` | Expose a [Prometheus view](/gate/reference/virtual-hosts/locations/#prometheus-metrics) on an exact location. |

<!-- gate:main -->

## Path and access rules

Only proxy routes can rewrite paths. Choose either `rewritePath` or
`stripPrefix`. **Only literal locations can enable `stripPrefix`.**
Rewrites and redirects preserve the incoming query. Leave `?` and `#` out
of targets. `{path}` includes the leading slash.

A route’s `access` replaces the entire host [policy](/gate/reference/access-policies/).
For API requests, `unauthenticated = "status401";` avoids sending the client
to a login page. A [signed link](/gate/reference/signed-links/) adds a
separate check.

## Serving files

For a complete example with two files and a browser cache check, see
[Serve a Nix-built site](/gate/guides/static-site/).

Pass a Nix package, a store subdirectory or a single file to `file.root`.
With the default `preprocess = true` for store inputs, Nix builds one
asset package per source and encoding list. It contains ordinary files,
smaller compressed variants and a sorted manifest. Gate embeds the manifest
and reads the selected bytes from that package. Changing the mount point,
fallback or access policy reuses the same package.

Choose a root intended for publication. Nix follows file and directory
symlinks inside the source output's dependency closure, including links in
the root itself. Each link keeps its name in the URL. A linked directory
includes its whole subtree. For example, `pkgs.linkFarm` can select just
the web directories of a larger package. Anyone with local store access
can read these files, even on protected routes.

- `/version` serves one file. `/app/` serves the directory's `index.html`.
  Gate redirects `/app` to `/app/` and preserves the query. Set
  `index = null;` to disable index lookup. An exact location serves the
  index at the declared path without adding a slash. Use the final URL for signed links.
- `fallback` is optional. An extensionless miss such as `/app/account`
  can return the HTML shell when the client explicitly accepts `text/html`.
  A missing `.js` file still returns 404. The fallback stays within the same
  route and policy.
- By default Gate offers Brotli and gzip when smaller than the original.
  Set `encodings = [ "br" "gzip" "zstd" ];` to include Zstandard or
  `encodings = [ ];` to keep only the original. Client weights take priority
  over the configured order. A range request prefers the original bytes.
  Listener compression skips these responses.
- Each variant has a strong ETag. Public URLs default to `no-cache` so
  browsers can revalidate after a deployment. Set `responseHeaders` for
  longer caching only when filenames change with content. Restricted
  assets use `private, no-store`.

Store paths must retain their Nix context, as in `"${site}/dist"` for
a package with a `dist` subdirectory. Broken links, cycles, targets outside
the closure, special files and names containing control characters, percent
signs or backslashes fail the build.

### Direct file reads

For a runtime directory such as `/srv/docs`, `preprocess` is always false.
You can also set `preprocess = false` on a store directory to skip the
entire build step. That directory must have no symlink components. Gate
opens files beneath it at request time and derives ETags from file metadata.
Supply `relative` and leave `index`, `fallback` and `encodings` unset.
To skip compression alone, keep preprocessing enabled and set `encodings = [ ];`.

Regex routes also need `relative` to say how captures map to filenames.
Templates skip index and fallback lookup even when preprocessed.
