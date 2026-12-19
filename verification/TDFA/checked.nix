# The build script copies the tagged bodies from the real selectors.rs.
# Run after cargo build, so any missing artifact or rejected certificate
# fails this package even if the ordinary compiler tests pass.
{ pkgs, package, hostCount }:
let
  spec = import ../study.nix { inherit pkgs; tagged = true; };
in
package.overrideAttrs (prev: {
  preBuild = (prev.preBuild or "") + ''
    export GATE_TDFA_DIR="$(mktemp -d)"
  '';
  postBuild = (prev.postBuild or "") + ''
    PATH="${pkgs.lean4}/bin:$PATH" LEAN_PATH="${spec}" \
      ${pkgs.python3}/bin/python3 -B ${./tools}/site.py "$GATE_TDFA_DIR" ${./Check.lean} ${toString hostCount}
  '';
})
