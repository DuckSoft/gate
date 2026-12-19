{ pkgs }:
let
  inherit (pkgs) lib;
  inherit (import ../nix/assets { inherit pkgs lib; }) mkAssets;
  # A regular tree and the same logical tree assembled across store outputs.
  data = pkgs.writeText "content" (lib.concatStrings (lib.replicate 1024 "<p>Hello</p>"));
  linked = pkgs.runCommand "gate-linked-tree" { } ''
    mkdir -p "$out/public/sub"
    ln -s ${data} "$out/public/sub/page.html"
    ln -s sub "$out/public/alias"
    ln -s ../sub/page.html "$out/public/sub/copy.html"
    ln -s sub/page.html "$out/public/sub.html"
    ln -s public "$out/site"
    echo "outside mount" > "$out/other"
  '';
  plain = pkgs.runCommand "gate-plain-tree" { } ''
    for dir in alias sub; do
      mkdir -p "$out/$dir"
      cp ${data} "$out/$dir/page.html"
      cp ${data} "$out/$dir/copy.html"
    done
    cp ${data} "$out/sub.html"
  '';
  tree = mkAssets { src = "${linked}/site"; };
  original = mkAssets { src = "${linked}/site/alias/page.html"; encodings = [ ]; };
in
pkgs.runCommand "gate-asset-check" { nativeBuildInputs = [ pkgs.jq ]; } ''
  diff -r ${tree} ${mkAssets { src = plain; }}
  test -z "$(find ${tree} -type l -print -quit)"
  test "$(find ${tree}/encoded -type f | wc -l)" -eq 2
  jq -e '
    (.[0] == 1) and
    ([.[1][][0]] == ["alias/copy.html","alias/page.html","sub.html","sub/copy.html","sub/page.html"]) and
    all(.[1][]; .[1] == "text/html" and [.[2][][0]] == ["identity","br","gzip"])
  ' ${tree}/manifest
  cmp ${original}/identity ${data}
  jq -e '.[1] | length == 1 and .[0][0] == "" and .[0][1] == "text/html" and
    ([.[0][2][][0]] == ["identity"])' ${original}/manifest
  touch "$out"
''
