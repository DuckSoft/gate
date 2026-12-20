This guide serves static files directly from the Nix store—no backend process
needed. When a browser visits `/docs/` and follows a link to `notes.txt`, both
files ship atomically inside the same NixOS generation as Gate.

Start from [your first local site](/gate/guides/first-site/), save this module
as `docs.nix`, and import it alongside `proxy.nix`. It adds `/docs` to the
existing `localhost` host while leaving `/` and `/healthz` unchanged.

<!-- gate:main -->

## Check the mount

After switching, request the directory with and without its trailing slash.

```sh
curl -4 -I 'http://localhost:8080/docs?lang=en'
curl -4 -fsS http://localhost:8080/docs/
```

The first request gets a `308` to `/docs/?lang=en`. The second gets
`index.html`. The slash matters because it makes the browser resolve
`notes.txt` to `/docs/notes.txt`. An exact location serves its index
at the declared URL and skips that redirect.

## Check compression and caching

`pkgs.linkFarm` gives the files their public names. Nix follows the links,
copies the selected files and keeps compressed variants only when they save
space. Compare the headers for the same 200 lines of text.

```sh
url=http://localhost:8080/docs/notes.txt
curl -4 -I "$url"
curl -4 -I -H 'Accept-Encoding: gzip' "$url"
```

Look for `Content-Encoding: gzip` on the second response. The two responses
have different strong ETags because the bytes differ. Reuse the first ETag
with the same encoding preferences.

```sh
etag=$(curl -4 -fsSI "$url" | tr -d '\r' | awk 'tolower($1) == "etag:" {print $2}')
curl -4 -I -H "If-None-Match: $etag" "$url"
```

A `304 Not Modified` lets the client reuse its copy. The default
`Cache-Control: no-cache` on a public asset asks the browser to revalidate.
That matters here because a later generation can change the contents of
`notes.txt` without changing its URL.

## Use your own files

Replace `site` with a package's web output, for example `"${frontend}/dist"`.
Check every link in that tree before publishing it. A link to a directory
can publish its entire subtree, including files from another store output
in the dependency closure. Use a small link farm to select only public files.

For a directory updated outside Nix, such as `/srv/docs`, specify a
`relative` template. Gate reads those files directly at request time.
See [Serving files](/gate/reference/virtual-hosts/actions/#serving-files)
for SPA fallback, direct reads and disabling precompression.
