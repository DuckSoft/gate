#!/usr/bin/env bash
# Run in an environment with matching Charon, rustc, Aeneas and Lean tools.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
backend=${AENEAS_LEAN:?Set AENEAS_LEAN to the built Aeneas backends/lean directory}
cd "$root"
fixture=$(nix build --no-link --no-write-lock-file --print-out-paths .#checks.x86_64-linux.policy)
imports=$(cd "$backend" && lake env printenv LEAN_PATH)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cd "$scratch"
cp "$fixture/example/policies.rs" .
charon rustc --preset aeneas --sysroot default --dest-file policies.llbc -- \
  --edition=2021 --crate-type=lib policies.rs
aeneas -backend lean -no-progress-bar -dest . policies.llbc

# The backend pins its own Lean version. Re-elaborate Gate's source here
# instead of importing incompatible oleans from the regular Nix check.
export LEAN_PATH="$scratch:$imports"
mkdir Spec
for module in Policy Refinement Spec/Claims Spec/IAP Native; do
  cp "$root/verification/$module.lean" "$module.lean"
  lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
lean -DwarningAsError=true -o Policies.olean Policies.lean
lean -DwarningAsError=true "$root/verification/aeneas/Proof.lean" | tee audit
for name in translated_decide translated_named; do
  grep -q "^'GateStudy\.Example\.$name' " audit
done
if grep -Ev 'depends on axioms: \[(propext|Quot.sound|Classical.choice)(, (propext|Quot.sound|Classical.choice))*\]$|does not depend on any axioms$' audit; then
  echo "Unexpected Lean axiom dependency or audit output" >&2
  exit 1
fi
