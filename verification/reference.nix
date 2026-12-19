# Only the optional checked build depends on Lean. No credentials, HTTP or
# identity provider discovery are needed to reproduce the native module.
{ pkgs, cfg }:
let
  spec = import ./spec.nix { inherit pkgs; };
  source = pkgs.writeText "gate-policy-source.json" (import ./source.nix {
    inherit cfg;
    inherit (pkgs) lib;
  });
in
pkgs.runCommand "gate-policy-reference.rs" {
  nativeBuildInputs = [ pkgs.lean4 ];
} ''
  export LEAN_PATH=${spec}
  lean -DwarningAsError=true --run ${./Check.lean} --emit ${source} "$out"
''
