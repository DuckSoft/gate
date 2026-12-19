{ lib, pkgs }:
let
  # Keep the string context of the output containing a mounted subdirectory.
  storeRootOf = path:
    if !lib.hasPrefix "${builtins.storeDir}/" path then
      throw "Gate assets require a path inside a Nix store output"
    else if builtins.dirOf path == builtins.storeDir then path
    else storeRootOf (builtins.dirOf path);
in {
  # Only the input and encoding list affect the expensive part of the build.
  mkAssets = { src, encodings ? [ "br" "gzip" ] }:
    let
      closure = pkgs.closureInfo { rootPaths = [ (storeRootOf "${src}") ]; };
      python = pkgs.buildPackages.python3.withPackages (p:
        lib.optional (builtins.elem "br" encodings) p.brotli);
    in pkgs.runCommand "gate-assets" {
      nativeBuildInputs = [ python ];
      source = src;
      inherit (builtins) storeDir;
      allowedPaths = "${closure}/store-paths";
      encodings = lib.concatStringsSep " " encodings;
    } ''
      python ${./prepare.py}
    '';

  checkedManifest = assets: fallback:
    let manifest = "${assets}/manifest";
    in if fallback == null then manifest else
      pkgs.runCommand "gate-checked-manifest" {
        inherit manifest fallback;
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
