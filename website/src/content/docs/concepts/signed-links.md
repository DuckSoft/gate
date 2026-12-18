---
title: Signed links
description: How Gate verifies expiring Nginx-compatible secure download URLs and how they interact with access policies.
---

Signed links allow an external application to mint time-limited URLs that Gate
verifies locally without querying a database or backend. The verification format
is compatible with Nginx's `ngx_http_secure_link_module`.

## Cryptographic construction

Each verifier declared under `services.gate.signedLinks.<name>` loads a shared
secret from disk via systemd `LoadCredential` (`$CREDENTIALS_DIRECTORY/signed-<name>`).

To authorize a request, the URL must carry two unique query parameters:

- `expires`: an unsigned integer Unix timestamp (seconds since epoch).
- `md5`: the unpadded URL-safe Base64 encoding of the MD5 digest computed over:

```text
MD5(expires || percent_decode(canonical_path) || secret)
```

Gate canonicalizes the request path first and then percent-decodes it before
hashing, matching Nginx's `$uri` variable. The decoded `md5` parameter is
compared against the expected digest in constant time.

## Verification order and error codes

Gate checks the signature **before** checking expiration so attackers cannot
probe expiration timestamps without knowing the secret:

1. If `expires` or `md5` is missing, duplicated, or malformed, or if the digest
   does not match, Gate returns **`403 Forbidden`**.
2. If the digest matches but `expires < now`, Gate returns **`410 Gone`**.
3. Otherwise the signed link check passes.

## Secret file formats

Two secret file formats are supported via `signedLinks.<name>.format`:

- **`"raw"` (default):** the entire file contents, with trailing whitespace
  trimmed.
- **`"nginx-set"`:** parses an existing Nginx snippet of the form
  `set $secure_link_secret 'value';` (rejecting whitespace, quotes, backslashes,
  `$`, or `;` inside the secret), easing migration from Nginx deployments.

## Interaction with access policies and static files

Signed link verification runs during the request checks stage, **before** route
authorization (`authorize()`):

- On a `public` route with `signedLink` set, a valid unexpired link grants
  access directly (for example, to a `file` action serving downloads).
- On a route that sets **both** `signedLink` and a non-public `access` policy,
  **both** must succeed. An invalid or expired link fails immediately with `403`
  or `410` before any OIDC redirect or forward-auth check runs.

Combining `signedLink` with `file.downloadNameParameter` lets the minting
application also suggest a `Content-Disposition` filename while Gate enforces
safe path resolution under `root`.

## Minting links and limitations

Gate does **not** include a CLI subcommand to generate signed links; links must
be minted by the issuing application using the formula above. For example, in
shell:

```bash
expires=$(( $(date +%s) + 3600 ))
path="/files/report.pdf"
secret="$(cat /path/to/secret)"
sig="$(printf '%s%s%s' "$expires" "$path" "$secret" | openssl dgst -md5 -binary | openssl base64 -A | tr '+/' '-_' | tr -d '=')"
echo "https://files.example.net${path}?md5=${sig}&expires=${expires}"
```

:::note[Security considerations of MD5]
Signed links use raw MD5 concatenation for direct compatibility with Nginx
`ngx_http_secure_link_module`, not HMAC-SHA256. Keep the shared secret high
entropy, avoid letting untrusted callers control the secret or suffix, and keep
expiration windows short.
:::

## See also

- [Signed links reference](/gate/reference/signed-links/)
- [Secrets and persistent state](/gate/operations/secrets-and-state/)
