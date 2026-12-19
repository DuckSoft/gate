# Store inputs are prepared once per source and set of encodings. Route policy
# and mount points are intentionally absent from the derivation inputs.
{ lib, pkgs, file }:
let
  python = pkgs.buildPackages.python3.withPackages (p:
    lib.optional (builtins.elem "br" file.encodings) p.brotli);
in pkgs.runCommand "gate-assets" {
  nativeBuildInputs = [ python ];
  source = file.root;
  encodings = lib.concatStringsSep " " file.encodings;
} ''
  python ${./assets.py}
''
