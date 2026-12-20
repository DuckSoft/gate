# Gate’s decision specification

The [Nix to Rust contract](Contract/README.md) first describes the merged
Nix configuration, then restricts it to successful Rust builds. Every
resulting program must preserve routing and access decisions. The complete
production theorem remains open.

The [tagged routing proofs](TDFA/README.md) establish ordered search
and symbolic register generation for every finite program in the regex
specification. The [extraction study](aeneas/README.md) follows production
Rust through Aeneas and reads the generated modules back from UTF-8.
The site comparisons below are separate diagnostics.

| Question | Where to start |
| --- | --- |
| How are the compiler stages, boundaries, and proof obligations structured (for humans & agent swarms)? | [Architecture & swarm handoff](ARCHITECTURE.md) and [Contract/Framework.lean](Contract/Framework.lean) |
| Which configurations count? | [Nix validity and Rust acceptance](Contract/README.md) |
| Does a native policy return the right Boolean and read the right claims? | [Runtime.accepted and Runtime.claims](aeneas/IAP/Runtime.lean) |
| What connects the generated functions to the right host? | [StreamProof](aeneas/Compose/StreamProof.lean) and [ModuleText](aeneas/Compose/ModuleText.lean) |
| How does Lean read `site.rs` decision metadata back from UTF-8? | [Contract/SiteText.lean](Contract/SiteText.lean) and [Contract/SiteCheck.lean](Contract/SiteCheck.lean) |
| When does the generated source preserve every decision? | [Producer.source, Producer.siteSource, and Producer.fullSource](aeneas/Compose/Producer.lean) |
| Which result uses the Rust path canonicalizer, runtime bounds guards, snapshot methods, and machine-sized capture offsets together? | [DaemonBoundary.request_with_extracted_path](aeneas/Compose/DaemonBoundary.lean), [PathProof](aeneas/Shared/PathProof.lean), [BoundsProof](aeneas/Shared/BoundsProof.lean), and [MachineRequest.fullRequests](aeneas/Compose/MachineRequest.lean) |
| What is verified vs. in the irreducible TCB? | [Verified vs. TCB audit table](ARCHITECTURE.md#verified-components-vs-irreducible-trusted-computing-base-tcb-audit) and [Remaining proof work](Contract/README.md#remaining-proof-work) |

Start with [`permit_iff`](Proof/Composition.lean). For an ordinary request on a
bound host, the model permits an action exactly when the path normalizes,
the route wins, its requested captures are valid, the other guards pass and
its effective access policy allows the request. The permit carries that
route’s original index, its action and the exact capture spans.

For example, suppose `/reports` is public and `^/reports/([0-9]+)$` requires a
finance policy. For `/reports/42?format=csv`, the selector sees `/reports/42`.
The pattern wins and group 1 occupies bytes `[9,11)`. A failed policy check
stops the request. An exclusion for `/reports/4` changes the eligible rules
*before* selection, so the public prefix can then win. [Examples.lean](Examples.lean)
runs both cases, including the client, scopes and claim sources.

## Run the checks

From the repository root on x86-64 Linux, run

```sh
nix build --no-link -L .#checks.x86_64-linux.spec
nix build --no-link -L .#checks.x86_64-linux.policy-proof
```

The first check needs Lean and its standard library. It elaborates all the
specification modules with warnings as errors, runs the examples, checks
[the axiom report](Audit.lean) and replays the modules with `leanchecker`.
The audit permits only `propext`, `Quot.sound` and `Classical.choice`.
`policy-proof` builds the Rust policy comparison and runs the independent
fixture checks. Both existing targets run under `nix flake check`.

The generator studies run **manually**. `nix build --no-link -L .#decision-contract`
checks the compiler contract and the independent policy token semantics.
`nix build --no-link -L .#tdfa-proof` compares capture machines with
decoded Rust selectors. [Extracting the production IAP generator and routing routines](aeneas/README.md)
requires a separate, version-matched Aeneas environment.

## Check a configured site

In the flake that defines your NixOS host, replace `myhost` with its name.

```sh
nix build --no-link -L .#nixosConfigurations.myhost.config.system.build.gateWithTdfaCheck
nix build --no-link -L .#nixosConfigurations.myhost.config.system.build.gateWithPolicyCheck
```

Each target builds a separate package without switching the system. The ordinary
`system.build.gate` and service keep their existing build dependencies.

### Tagged routing

`gateWithTdfaCheck` reads each tagged selector body from `selectors.rs` and
checks the decoded machine against the host's graph before optimization.
It reports how many hosts use a plain DFA and skips those hosts. A failed
check, an unknown template or exhaustion of the state-pair budget fails
this target. See [the TDFA checker](TDFA/README.md) for the invariant,
the concrete kernel proof and the limits of this comparison.

### Native OIDC

`gateWithPolicyCheck` compares the **whole `policies.rs` that Rust includes**.
It checks native OIDC dispatch only. It makes no calls to an identity
provider and reads no client secrets.

1. [The projection](source.nix) lists providers, field declarations, scope
   requirements and policies by name, in Nix attribute order. An explicit
   `forward` entry keeps the original policy index occupied. A missing
   `allow` produces a separate `login` node.
2. [The checker](Check.lean) binds these names independently of the Rust
   compiler. It checks the schema and the selector limits, resolves claim
   slots, and constructs a [match program](Native.lean). Its [printer](Render.lean)
   produces the expected module, including literal escaping and the final
   denial arm.
3. [The build script](../build.rs) writes the Rust compiler's output, reads
   back that file and compares it with the Lean reference. A mismatch,
   even a whitespace change, fails the checked build. The proxy continues
   to execute native Rust. No checker runs on a request.

For a printer change, update both printers, rerun `policy-proof` and
replay [the generator proof](aeneas/README.md#replay-the-generator-proofs). The
fixtures include an empty table, a small mixed policy and a larger site
with two clients, an external policy, Unicode and the expression limits.
The check changes provider IDs, conditions, literals, default denial,
claim declarations and tape edges to confirm that mismatches are rejected.

## Read the contracts

| Module | Definition or theorem to read |
| --- | --- |
| [Path](Spec/Path.lean) | `canon` works on path bytes. `canonical_of_success` proves idempotence, path shape and printable ASCII on success. |
| [Captures](Spec/Captures.lean) | `search` tries starts in order and follows preferred Thompson branches first. `projection_valid` preserves the requested order, distinguishes missing from empty and bounds every returned interval. |
| [Routing](Spec/Routing.lean) | `winner_iff` and `unique` characterize the least eligible rank. `hit_iff` links it to the winning rule’s captures. Bad projections are terminal. |
| [Tagged machines](TDFA/Certificate.lean) | `sound` proves equality of the winning route and every endpoint for all graphic byte strings. `normalized` specializes this to every successful normalization. |
| [Tagged composition](TDFA/Dispatch.lean) | `checked_dispatch` connects a checked selector to native policy dispatch given a correct original machine and linked policy table. |
| [Claims](Spec/Claims.lean) | `extraction_agrees` relates ordered extraction to literal keys under unique field names. `narrower_grants` fixes both documents and varies the original and current scope grants. |
| [IAP](Spec/IAP.lean) | `branch_correct` covers nonempty lists. `extracted_tape` connects named evaluation to ordered extraction, slot resolution and the indexed [policy compiler](Policy.lean). `wrong_client` includes login-only policies. |
| [Dispatch](Spec/Dispatch.lean) | `decidePath` selects once. The same index determines the access check and action. Public access, an external decision and native OIDC are distinct cases. |
| [Composition](Proof/Composition.lean) | `no_fallback` fixes the refused route. `permit_mono` shows that removing normalized evidence cannot introduce a permit when the other checks are fixed. `tape_dispatch` instantiates the native policy part of `compose` with the [Lean tape runner](Refinement.lean). |
| [Native dispatch](Native.lean) | `dispatch_correct` accounts for all policy and provider IDs, including gaps. `named_correct` proves agreement with the named selector for a session of the bound schema. |
| [Native composition](Proof/Native.lean) | `dispatch_agrees` lifts these results through identity checks and the ordinary route decision, assuming the site and table share the same policy bindings. |
| [Rust source](Render.lean) | `accepted_program` gives a witness whose bytes match the accepted file and whose modeled behavior satisfies the dispatch and selector theorems. |
| [Production IAP generator](aeneas/IAP/EmitterProof.lean) | `accepted_source` gives the complete file and its token semantics for every accepted build in the typed model. `named_claims` connects the result to the original policy and claim evidence. |

`permit_mono` allows an authenticated session to disappear. If the session
remains, it fixes the subject and client schema. Each field in the weaker
snapshot must contain a subset of its previous values. Deleting a non-string
element from a malformed JSON array can make that array valid, so the theorem
does not apply to arbitrary edits to raw documents. A later refresh can also
restore fields within the original grant.

## Where the proof ends

The [compiler contract](Contract/README.md) starts with named declarations.
The ordinary dispatch model works after inheritance and assignment of
original route and policy indices. It assumes a supplied
ordered regex program, resolved group numbers and a validated client
registration. The model reads already verified documents. Host selection,
HTTP-01, redirects before selection and reserved endpoints precede this
ordinary request branch. Other request guards and external authentication
supply their own decisions. An action includes its template plan as opaque
data. Rendering that plan and serving the request are separate operations.

The regex reference interpreter can backtrack. Its branch bound counts the
remaining program counters at this position and all counters at later
positions. Lean checks that each visit fits this bound. The interpreter
defines a result independently of the optimized selector’s time and space
behavior.

The [IAP proof](aeneas/IAP/Runtime.lean) covers all accepted inputs of
the modeled generator, including unknown IDs and missing claims.
It interprets the printed policy with the extracted snapshot methods.
The claim extraction contract starts from already verified documents.

The [combined proof](aeneas/Compose/Producer.lean) has three distinct boundaries.
The Nix projection must supply valid declarations. The site adapter and
each successful host compilation must satisfy `Producer.Local`, including
the construction and emission traces for that host. Finally, the target
must implement the operations of the source readers. Lean proves the
implication for every accepted build. Connecting these premises to the
entire production toolchain is still open.

The [per-machine comparison](TDFA/Certificate.lean) checks a different
property. It compares a particular exported graph and a decoded selector.
The universal theorem takes no exported graph or example configuration
as an acceptance filter.

See [the verification plan in #35](https://github.com/peigongdsd/gate/issues/35#issuecomment-7867144732).
