# Replay the mathematical contract independently of the Rust toolchain.
{ pkgs }:
pkgs.runCommand "gate-decision-spec" {
  nativeBuildInputs = [ pkgs.lean4 ];
} ''
  cp ${./Policy.lean} Policy.lean
  cp ${./Refinement.lean} Refinement.lean
  cp ${./Native.lean} Native.lean
  cp ${./Render.lean} Render.lean
  cp ${./Examples.lean} Examples.lean
  cp ${./Audit.lean} Audit.lean
  mkdir Spec Proof
  cp ${./Spec}/*.lean Spec/
  cp ${./Proof}/*.lean Proof/
  export LEAN_PATH=.
  lean --version
  modules=(
    Policy Refinement
    Spec.Path Spec.Captures Spec.Routing
    Spec.Claims Spec.IAP Spec.Dispatch Spec.Transform
    Native Render Proof.Composition Proof.Native Proof.Transform Examples
  )
  for name in "''${modules[@]}"; do
    path=$(echo "$name" | tr . /)
    lean -DwarningAsError=true -o "$path.olean" "$path.lean"
  done
  lean -DwarningAsError=true Audit.lean >audit
  cat audit
  test -s audit
  if grep -Ev 'depends on axioms: \[(propext|Quot.sound|Classical.choice)(, (propext|Quot.sound|Classical.choice))*\]$|does not depend on any axioms$' audit; then
    echo "Unexpected Lean axiom dependency or audit output" >&2
    exit 1
  fi
  leanchecker -v "''${modules[@]}"
  mkdir "$out"
  mkdir "$out/Spec"
  cp audit Policy.olean Refinement.olean Native.olean Render.olean "$out/"
  cp Spec/{Claims,IAP}.olean "$out/Spec/"
''
