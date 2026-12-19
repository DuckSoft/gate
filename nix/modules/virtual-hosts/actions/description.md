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

Pass a directory or a single file directly to `file.root`. Nix builds a
sorted manifest and precompresses eligible files once per input and
encoding list. The binary contains the index. The bodies stay in the
Nix store. Use only public build inputs there, even for protected routes.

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
a package with a `dist` subdirectory. Use regular files and directories.
Symlinks, special files and names containing control characters, percent
signs or backslashes fail the build.

For a runtime directory such as `/srv/docs`, specify `relative` to select
a file at request time. Regex routes also need `relative` to say how captures
map to filenames. When given a template, Gate skips index and fallback lookup.
