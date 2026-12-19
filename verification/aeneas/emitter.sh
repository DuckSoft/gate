#!/usr/bin/env bash
# Use the tool versions in README.md. Only the standard Aeneas backend
# and the Rust code used by gate-codegen are inputs to extraction.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
backend=${AENEAS_LEAN:?Set AENEAS_LEAN to the built Aeneas backends/lean directory}
imports=$(cd "$backend" && lake env printenv LEAN_PATH)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"
cp "$root/gate-codegen/src/policy/"{input,emitter}.rs .
printf '%s\n' 'pub mod input;' 'pub mod emitter;' > generator.rs
cp "$root/gate-codegen/src/tagged/moves.rs" .
charon rustc --preset aeneas --sysroot default --start-from 'crate::emitter::module' \
  --dest-file generator.llbc -- --edition=2021 --crate-type=lib -Adead-code generator.rs
# Only the traversal and its dependencies are relevant here. The derived
# Debug and Hash implementations on Source are outside the call graph.
charon rustc --preset aeneas --sysroot default --start-from 'crate::lower' \
  --dest-file moves.llbc -- --edition=2021 --crate-type=lib moves.rs
for input in generator.llbc moves.llbc; do
  aeneas -backend lean -loops-to-rec -use-lean-modules false -no-progress-bar -dest . "$input"
done
if grep -En '(^|[^[:alnum:]_])(sorry|axiom|admit|opaque)([^[:alnum:]_]|$)' Generator.lean Moves.lean; then
  echo 'Incomplete translation of an emitter' >&2
  exit 1
fi
export LEAN_PATH="$scratch:$imports"
mkdir Spec Proof Contract TDFA IAP
cp "$root/verification/aeneas/IAP/"*.lean IAP/
for module in Policy Refinement Spec/Path Spec/Claims Spec/Captures Spec/Routing \
    Spec/IAP Spec/Dispatch Native Render Proof/Composition Proof/Native TDFA/Machine \
    Contract/Input Contract/Rust Contract/Link Contract/Compiler Contract/Predicate; do
  cp "$root/verification/$module.lean" "$module.lean"
  lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
for module in Generator IAP/Writer IAP/Lookup IAP/Expression IAP/Dispatch IAP/Marshal Moves; do
  lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
for module in Emitter Moves; do
  lean -DwarningAsError=true "$root/verification/aeneas/${module}Proof.lean" | tee -a audit
done
for name in literal_correct index_correct expression_correct module_correct policy_module \
    accepted_source named_claims iap_correct request; do
  grep -Fq "'GateStudy.EmitterProof.$name' " audit
done
for name in lower_correct every_path; do
  grep -Fq "'GateStudy.MovesProof.$name' " audit
done
if grep -Ev 'depends on axioms: \[(propext|Quot.sound|Classical.choice)(, (propext|Quot.sound|Classical.choice))*\]$|does not depend on any axioms$' audit; then
  exit 1
fi
