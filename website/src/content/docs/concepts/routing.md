---
title: Routing and precedence
description: How Gate canonicalizes paths, ranks locations and patterns, applies exclusions, and expands capture templates.
---

Gate compiles every virtual host's `locations` and `patterns` into a single
deterministic finite automaton at build time. Every request path resolves to at
most one winning route in a single forward pass—there is no runtime regex
backtracking and no fallback after an access denial.

## Path canonicalization

Before route matching, Gate transforms the raw request path into a
`CanonicalPath` guaranteed to contain only printable ASCII bytes (`0x21`–`0x7E`,
excluding spaces and control characters).

Canonicalization performs three steps:

1. **Reject malformed input (`400 Bad Request`).** Paths that do not start with
   `/`, contain `//`, `\`, `?`, `#`, ASCII control characters or spaces,
   malformed `%XX` escapes, percent-encoded control characters, percent-encoded
   `%` (`%25`), `/` (`%2F`), or `\` (`%5C`), or dot segments (`.` or `..`) are
   rejected.
2. **Normalize percent-encoding.** Unreserved ASCII characters (`A-Za-z0-9-._~`)
   are decoded; all other `%XX` escapes are normalized to uppercase hex.
3. **Encode non-ASCII bytes.** Any raw byte `>= 0x80` is percent-encoded as
   uppercase `%XX`.

The query string is kept separate from the path throughout routing and
canonicalization, and is re-appended only when forwarding to an upstream or
expanding a redirect if appropriate.

## Route kinds and precedence

A virtual host can declare literal routes under `locations` and ordered regular
expressions under `patterns`. Gate ranks eligible routes by a total
lexicographic order:

| Priority | Route kind | Match semantics | Tie-breaking |
| --- | --- | --- | --- |
| 1 (highest) | `locations` with `match = "exact"` | Canonical path equals the encoded location key | Unique by attribute key |
| 2 | `patterns` (regex) | Rust regex search succeeds anywhere in the canonical path (respecting anchors such as `^` and `$`) | Declaration order in the `patterns` list (first match wins) |
| 3 (lowest) | `locations` with `match = "prefix"` (default) | Segment-boundary prefix match | Longest encoded prefix wins |

### Segment-boundary prefix matching

A literal prefix location matches on path segment boundaries, not raw byte
prefixes:

- A prefix ending in `/` (such as `/` or `/api/`) matches any path starting with
  that string.
- A prefix not ending in `/` (such as `/api`) matches `/api` exactly and any
  path starting with `/api/`, but does **not** match `/apiv2`.

### Raw byte-prefix exclusions (`excludePrefix`)

Any location or pattern may specify `excludePrefix` (a list of paths). When a
request path matches an exclusion, that route is ineligible and Gate continues
evaluating lower-priority routes.

:::note[Exclusions use raw byte prefixes]
Unlike `match = "prefix"`, `excludePrefix` checks raw byte prefixes. Excluding
`"/ap"` suppresses both `"/ap"` and `"/api"`. Use a trailing slash (such as
`"/ap/"`) if you only want to exclude paths beneath a directory segment.
:::

Because `patterns` are ranked in declaration order, placing pattern `b` before
pattern `a` means `b` wins on `/ab` even though `a` appears earlier in the path.

## Non-ASCII literals and regexes

- Literal `locations` keys and `excludePrefix` entries may contain UTF-8; Gate
  percent-encodes non-ASCII bytes at build time so they match the canonicalized
  path.
- Regex `patterns` must be pure ASCII. To match non-ASCII characters in a regex,
  match their uppercase percent-encoded bytes (for example `%C3%A9` for `é`).
- Word-boundary assertions (`\b`, `\B`) are rejected at build time because the
  automaton operates on byte classes without lookaround assertions.

## Captures and template expansion

When a regex pattern is used with `rewritePath`, `redirect.target`, or
`file.relative`, Gate's tagged DFA (TDFA) records the exact byte spans of the
referenced capture groups during the same single pass that selects the route.

- **Regex routes** use `regex_automata` interpolation syntax: `$1`, `${1}`,
  `$name`, `$0` (whole match), and `$$` (literal `$`). Unknown group names or
  unmatched optional groups expand to the empty string.
- **Literal routes** treat `$` as ordinary text—no regex interpolation runs.
- **`{path}` substitution** runs once on the concatenated result *after* capture
  interpolation. If a regex capture produces `{path}` across piece boundaries,
  the resulting token is replaced with the canonical request path.

The fragment below shows how exact, pattern, and prefix routes combine on one
host:

```nix
# Configuration fragment for services.gate.virtualHosts.<name>
{
  locations = {
    "/healthz" = { match = "exact"; returnStatus = 204; };
    "/api" = { proxyTo = "api"; stripPrefix = true; };
    "/" = { proxyTo = "frontend"; };
  };
  patterns = [
    {
      regex = "^/docs/v([0-9]+)/(.*)$";
      redirect = { status = 301; target = "/archive/$1/$2"; };
    }
  ];
}
```

Here `/healthz` matches the exact route; `/docs/v2/intro` matches the regex
pattern before the `/` prefix; `/api/users` matches `/api` and forwards `/users`
to the `api` upstream; `/apiv2` misses `/api` and falls through to `/`.

## Route actions

Every route must specify exactly one action:

| Action | Behavior |
| --- | --- |
| `proxyTo` | Forward to a named upstream pool. Supports `stripPrefix` (literal locations only; `/` preserves the path) or `rewritePath` (mutually exclusive). |
| `returnStatus` | Return a local empty response with status `204` or `400`–`599`. |
| `redirect` | Return a `301`, `302`, `303`, `307`, or `308` response to a path template or fixed `http(s)://` origin + path template. |
| [`file`](/gate/reference/virtual-hosts/actions/#serving-files) | Serve a precomputed Nix store asset or a file beneath a runtime directory. Both support conditional requests and single byte ranges. |
| [`metrics`](/gate/reference/virtual-hosts/locations/#prometheus-metrics) | Expose a Prometheus view at an exact location. |

## Native vs. table compilation (`routing.tablePrefixes`)

By default, Gate emits native Rust branch code for a host's selector. For hosts
with large route tables where native code would grow too large for `rustc`, set
`routing.tablePrefixes` to compile specific path subtrees (or `"/"` for the
whole host) as compact byte-literal lookup tables. Switching between native and
table execution does not change route precedence or capture results.

## No fallback after denial

Route selection finishes before request checks and authorization run. If a
request matches a protected route `/admin` and fails its IP allowlist, signed
link check, or access policy, Gate returns `403` (or `401`/`302`/`410`) and
stops. It never re-routes the request to a broader `/` location.

## See also

- [Locations reference](/gate/reference/virtual-hosts/locations/)
- [Patterns reference](/gate/reference/virtual-hosts/patterns/)
- [Route actions reference](/gate/reference/virtual-hosts/actions/)
- [Routing options reference](/gate/reference/virtual-hosts/routing/)
- [Route selection internals](/gate/internals/routing-compiler/route-selection/)
