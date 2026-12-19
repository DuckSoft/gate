# Mount points and policies never affect the potentially expensive asset build.
{ lib, pkgs, file }:
let
  python = pkgs.buildPackages.python3.withPackages (p:
    lib.optional (builtins.elem "br" file.encodings) p.brotli);
  directory = pkgs.runCommand "gate-assets" {
    nativeBuildInputs = [ python ];
    source = file.root;
    encodings = lib.concatStringsSep " " file.encodings;
  } ''
    python ${./assets.py}
  '';
  manifest = "${directory}/manifest";
in {
  inherit directory;
  manifest = if file.fallback == null then manifest else
    pkgs.runCommand "gate-checked-manifest" {
      inherit manifest;
      inherit (file) fallback;
      nativeBuildInputs = [ pkgs.buildPackages.python3 ];
    } ''
      python - <<'PY'
      import json, os
      with open(os.environ["manifest"], encoding="utf-8") as f:
          _, entries = json.load(f)
      name = os.environ["fallback"]
      if not any(key == name and mime == "text/html" for key, mime, _ in entries):
          raise ValueError(f"Gate file.fallback {name!r} must be an HTML asset in the mount")
      PY
      ln -s "$manifest" "$out"
    '';
}
