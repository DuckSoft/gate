# Testing Gate

Use `nix develop` for the pinned Rust toolchain and native dependencies. The
locked workspace requires Rust 1.95 or newer. Before submitting a change run
`cargo fmt --all --check` and
`cargo clippy --locked --workspace --all-targets -- -D clippy::all`.
Both checks are part of `nix flake check`.

After changing module options, regenerate the [options reference](docs/options.md)
with `nix build .#options && cat result > docs/options.md`.
Keep the [configuration guide](docs/README.md#module-outline) in sync. The
`options` check compares the committed reference with the module output and
checks that the guide links to every published option.

### Preview the generated manual

The [manual](https://peigongdsd.github.io/gate/) combines hand-written pages
with [guides](nix/manual/guides.nix) and a generated
[configuration reference](https://peigongdsd.github.io/gate/configuration/).
The [flat reference](docs/options.md) remains available.

From the repository root, build the static site and serve it under the
same path as GitHub Pages.

```sh
preview=$(mktemp -d)
nix build .#docs --out-link "$preview/gate"
python3 -m http.server 8080 --bind 127.0.0.1 --directory "$preview"
```

Open <http://127.0.0.1:8080/gate/>. To review a pull request without Nix,
extract its `gate-manual` artifact and serve the directory containing
`gate/` with the same Python command.

### Add a guide

Register the article in [`nix/manual/guides.nix`](nix/manual/guides.nix)
in reading order. Keep its prose and module in `nix/manual/guides/`.
The `localSite` fixture checks a fragment alongside the same
[localhost module](examples/localhost.nix) that readers start with. Use
`complete` when the guide supplies the entire configuration. Insert
`<!-- gate:main -->` where the checked example should appear.

### Document a configuration component

Keep field descriptions, defaults and types on the original Nix options.
To give a collection a page, wrap the declaration in
`gateLib.section (import ./manual.nix)`. See the
[listener declaration](nix/modules/listeners/default.nix) and
[its metadata](nix/modules/listeners/manual.nix). The generator derives
the page key from the option path. Moving the directory preserves its URL.

1. Write the introduction in `description.md` and load it with
   `builtins.readFile`. A short Markdown string works too.
2. Put a NixOS module in `example.nix`. Set `examples.main` to
   `{ file = ./example.nix; fixture = "host"; }` and put
   `<!-- gate:main -->` on a line by itself in the description. Each named
   example needs one marker. Use `complete` for a self-contained site or
   choose [a fixture](nix/manual/fixtures.nix) that supplies the missing
   components. The manual evaluates the same file it displays.
3. List substantial subtopics in `children` in reading order, using keys
   relative to the component. Unlisted fields appear on the nearest page.
   Use `related` for links to other sections by their full keys relative to
   `services.gate`, without placeholders. See the
   [OIDC example](nix/modules/oidc/manual.nix).

A page with `about` explains a particular option without moving it.
A page with `shared` owns fields common to the named collections. The
build rejects differences in those fields, broken references, unplaced
examples and missing field anchors. No website navigation edit is needed.

The examples exercise NixOS option evaluation and Gate's site renderer.
They do not start services, contact issuers, compile a proxy for each
example or verify deployment-specific permissions.

- `nix build .#options-json` exports the section metadata and public options.
- `nix build .#checks.x86_64-linux.claims-example` renders the
  [example module](examples/claims.nix) inside a protected HTTPS site.
- `nix build .#docs` generates the reference, builds Starlight and checks
  links, anchors and search assets. The Gate manual workflow uploads a
  preview for pull requests. On `main`, it publishes the checked site to
  GitHub Pages. Run the workflow on `main` to retry a deployment.

### Full checks

Run the same checks as GitHub Actions from the repository root on Linux. Enable Nix
flakes and make KVM available to the Nix builder and to the user running the
benchmark.

```sh
nix flake check --no-update-lock-file --no-write-lock-file -L
bash tests/benchmark.sh > benchmark.json
```

For a quicker iteration, build a single check, for example
`nix build --no-link -L .#checks.x86_64-linux.render`.

| Check | What it exercises |
| --- | --- |
| `examples` | Render each [configuration guide](docs/README.md#examples) module into Rust independently |
| `keycloak` | Sign in to a disposable realm and exercise allow and deny decisions with ID token and UserInfo claims |
| `gate` | Release build, generated selector comparisons against an independent matcher, pruning equivalence, compiler limits and build-failure messages, session persistence and upstream selection |
| `render` | Nix option descriptions, invalid declarations, named transports and shortcuts, multiple Nebula networks, listener collisions, provider overrides, scoped firewall rules, fixed redirect origins, systemd restrictions, credential delivery, generated Rust values, typed references and inherited metric views |
| `policy` | Compare compiled native Rust and indexed instructions with the pre-migration closures and a Nix group evaluator |
| `spec` | Replay the [Lean decision specification](verification/README.md) for path routing, native IAP and dispatch, audit axioms and run examples |
| `policy-proof` | Check emitted native modules against Lean, reject mutations and compare the two instruction runners |
| `build-failure` | A host with an unsupported pattern fails the configured build with an explanation |
| `service` | Shared workers, listener isolation, shutdown and bind failure recovery, table handoffs and captures, non-ASCII locations, network restrictions, upstream refusal and recovery, read timeouts and POST delivery after disconnect |
| `login` | Private directory permissions, browser login, concurrent two-app sign-ins through a shared callback, policy rebuild and rollback with an existing session, refresh-token rotation across restart, group changes, issuer outages, WebSocket reconnects, logout during renewal, policy enforcement, TLS resumption, concurrent aliases, file ranges, caching and streaming. Checks query preservation and upload limits over HTTP/1.1, HTTP/2 and HTTP/3, plus multiplexed HTTP/3 cancellation, backpressure, truncation, trailers, shutdown and UDP bind failure |
| `kanidm` | Discovery against a locally provisioned Kanidm client and the authorization redirect, including the shared callback URI and PKCE |
| `tailscale` | Interface isolation on port 443, reusable device bindings, optional and required readiness, repeated device replacement, HTTP/1.1 through HTTP/3, independent certificate retrieval and rotation using the Tailscale CLI and a local API fixture |
| `dns01` | Wildcard issuance, renewal with an open connection and recovery from an invalid replacement |

For a quick compiler check, run `cargo test --locked -p gate-codegen`.
It compiles and runs the Rust emitted for the same routes natively, with
some table prefixes and as a whole-host table, then compares each result with
the reference matcher. The capture tests compare exact byte ranges,
including empty and absent groups. They also compile all three backends
for every three-step composition of two-cell register assignments, and
exercise the work limit during partition refinement. A separate finite check pairs the reduced
machine with each rule's independent search and checks precedence and
endpoint equality for every input length on its fixtures.
Run the optional `nix build --no-link -L .#tdfa-proof` to compare
the pre-optimization machines with the decoded Rust bodies. If you change
the emitted syntax, update the [decoder](verification/TDFA/tools/decode.py)
and [mutation tests](verification/TDFA/tools/mutations.py) together.
Use `cargo test --locked --workspace` for both Rust crates.

The VM tests use local fixtures. No production certificates, DNS credentials or
identity provider accounts are needed. Nix can reuse successful check outputs
when their inputs are unchanged.

### Testing identity-aware access

Run `nix build --no-link -L .#checks.x86_64-linux.{render,spec,policy,policy-proof,login,kanidm,keycloak}`.

- `render` checks option paths, provider references and scope dependencies.
- `spec` checks the [routing and authorization contracts](verification/README.md)
  and [their composition](verification/Proof/Composition.lean) using Lean and
  its standard library. It runs independently of the Rust build and VMs.
- `policy` compares every ordered binary selector with up to three leaves over
  three group names against every subset of those groups. It also checks case,
  duplicate names, escaping, depth and width limits, mixed claim expressions,
  a gap for an external policy and schema hashes for literal keys. Only the
  test imports [the old predicate printer](tests/legacy-predicate.nix).
- `policy-proof` rebuilds the native module from the named Nix options and
  compares every byte of the generated Rust, plus every atom and both edges
  of the comparison tape. It checks rejection of changed inputs and outputs.
  It also compares the Rust and Lean tape runners on every forward-only
  tape of up to four instructions and all per-instruction truth assignments.
  See [the proof boundaries](verification/README.md) for the optional
  per-site build. For changes to the native generator, also run the
  [manual Aeneas proofs](verification/aeneas/README.md#replay-the-generator-proofs).
- `login` uses a programmable issuer for complete sign-ins and renewals.
  It checks ID token and UserInfo fields, subject binding, narrowed scopes,
  removed values and recovery after a timeout during refresh token rotation.
  Eight browsers each start two logins and finish them in reverse order.
  A separate test keeps the same browser and redb state while switching to a
  stricter Gate build and back. The protected route must return 200, 403, then
  200 again without another issuer request. A second client changes its
  schema in that build. Its old session must stop working until rollback.
- `kanidm` replaces the shared issuer with a real Kanidm server. It stops
  before interactive sign-in, so it needs no user account.
- `keycloak` imports a disposable realm and signs in a test user. Gate must
  match the ID token name and the UserInfo team, then deny the admin route.

### Testing timeout changes

Run the `render`, `service` and `login` checks together when changing timeouts.

```sh
nix build --no-link -L .#checks.x86_64-linux.{render,service,login}
```

- [Render](tests/render.nix) checks inheritance, equivalent durations,
  migration diagnostics and the seconds compiled into the site.
- [Service](tests/keepalive.py) keeps client sockets open while Gate expires
  them. It checks reuse, renewal after another request, EOF on the original
  sockets and recovery of the daemon's file descriptors. The
  [service VM](tests/service.nix) checks backend pool expiry separately.
- [Login](tests/traffic.py) checks HTTP/1.1 reuse over TLS, quiet active
  responses and HTTP/2 streams sharing one connection.

Keep the original socket when testing reuse. A client that reconnects
automatically can return a successful response even if Gate closed the
connection too early.

## Reading the benchmark

After the correctness checks, GitHub Actions builds the NixOS test driver and runs it
directly. Each run boots a fresh four-vCPU guest, even on a Nix cache hit.
The JSON in the workflow log contains all three rounds and their medians.
To reproduce it, run the benchmark command above on its own.

| HTTP/2 workload | Requests per round | What it measures |
| --- | ---: | --- |
| `local` | 40,000 | TLS, routing and a local 204 on the secondary listener |
| `capture` | 40,000 | TLS, a regex capture and a 302 redirect from `/move/item` to `https://docs.test:8443/guide/item` |
| `proxy` | 2,000 | TLS, prefix stripping and a 128 KiB response from the local HTTP/1.1 backend |
| `login` | 2,000 | The same identity and backend with a login-only policy on `/signed-in` |
| `iap` | 2,000 | TLS, an existing session, a group selector and a proxied identity response from `/api` |
| `claims` | 2,000 | The same session and upstream with a mixed ID token and UserInfo rule on `/finance` |

The IAP client signs in once before warm-up. The guest checks that the issuer
receives no further requests during warm-up or any measured round.

Each workload starts with a 10% warm-up. Two h2load threads use eight
connections with up to four streams each. Access logging is disabled.
Throughput includes client startup and connection setup. The p50, p95 and p99
latencies come from individual request times. Gate CPU time per request and
average cores used come from the service cgroup. Peak cgroup memory covers
the entire run, including startup. RSS measures the Gate process before load,
after each round and after two seconds of idle time.

The client, backend and Gate share the guest. Compare several runs on the
same runner, especially for tail latency. These short runs cannot establish
long-term memory growth or production capacity. CI blocks publication if the
guest fails, Gate restarts during measurement, or protocol, request counts,
statuses or aggregate body sizes differ from expectations. Timing and memory
values are reported without thresholds.

## GitHub Actions

[Gate CI](.github/workflows/ci.yml) runs the same flake checks and benchmark
on pull requests to any branch and pushes to `main`, skipping Markdown-only
changes. Tag pushes and manual runs always run the full suite. It uses an Ubuntu x64
runner with KVM. The job summary shows median results and memory usage.
The benchmark step logs the full JSON report.

Only the compiled Rust dependency closure is cached, keyed by its Nix store
path. Site binaries, VM checks and measurements run fresh. Rerun a successful
job to compare a warm cache with the first build. Check the **Restore Rust
dependencies** step to confirm a cache hit.

## Publishing

[GitHub](https://github.com/peigongdsd/gate) is the canonical repository.
Open pull requests there and publish releases from GitHub. Gitea no longer
runs CI or pushes commits to GitHub.
