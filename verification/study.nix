# Opt-in proof development. The existing spec and policy CI targets do
# not import this file or any of the modules below.
{ pkgs, tagged ? false }:
let
  base = import ./spec.nix { inherit pkgs; };
  name = if tagged then "tdfa" else "decision-contract";
  modules = if tagged then [
    "TDFA.Machine" "TDFA.Certificate" "TDFA.Dispatch"
  ] else [
    "Contract.Input" "Contract.Rust" "Contract.Link" "Contract.Budget" "Contract.Compiler" "Contract.Predicate"
  ];
  audit = if tagged then ./TDFA/Audit.lean else ./Contract/Audit.lean;
in
pkgs.runCommand "gate-${name}-study" {
  nativeBuildInputs = [ pkgs.lean4 ];
} ''
  export LEAN_PATH=.:${base}
  mkdir Spec Proof Contract TDFA
  cp ${./Spec}/*.lean Spec/
  cp ${base}/Spec/*.olean Spec/
  cp ${./Proof}/*.lean Proof/
  ${if tagged then ''
    cp ${./TDFA/Machine.lean} TDFA/Machine.lean
    cp ${./TDFA/Certificate.lean} TDFA/Certificate.lean
    cp ${./TDFA/Dispatch.lean} TDFA/Dispatch.lean
  '' else ''
    cp ${./Contract}/*.lean Contract/
  ''}
  modules=(Spec.Path Spec.Captures Spec.Routing Spec.Dispatch
           Proof.Composition Proof.Native ${builtins.concatStringsSep " " modules})
  for name in "''${modules[@]}"; do
    path=$(echo "$name" | tr . /)
    lean -DwarningAsError=true -o "$path.olean" "$path.lean"
  done
  lean -DwarningAsError=true ${audit} > audit
  cat audit
  test -s audit
  if grep -Ev 'depends on axioms: \[(propext|Quot.sound|Classical.choice)(, (propext|Quot.sound|Classical.choice))*\]$|does not depend on any axioms$' audit; then
    exit 1
  fi
  leanchecker -v "''${modules[@]}"
  mkdir -p "$out/Spec" "$out/TDFA"
  cp audit "$out/"
  cp Spec/Path.olean "$out/Spec/"
  ${pkgs.lib.optionalString tagged ''cp TDFA/*.olean "$out/TDFA/"''}
''
