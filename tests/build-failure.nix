{ pkgs, module }:
# A host whose routes cannot compile must fail the configured build with an
# explanation instead of falling back to a slower matcher.
let
  inherit (pkgs) lib;
  configured =
    host:
    (pkgs.nixos {
      imports = [ module ];
      boot.isContainer = true;
      system.stateVersion = lib.trivial.release;
      services.gate = {
        enable = true;
        listeners.test = {
          addresses = [ "127.0.0.1" ];
          port = 8099;
          protocol = "http";
        };
        virtualHosts."words.test" = {
          publicOrigin = "http://words.test:8099";
          listeners = [ "test" ];
          access = "public";
        } // host;
      };
    }).config.system.build;
  assets = import ../nix/assets { inherit lib pkgs; };
  pack = src: assets.mkAssets { inherit src; encodings = [ ]; };
  badLink = target: pkgs.testers.testBuildFailure (pack (
    pkgs.runCommand "gate-invalid-link" { inherit target; } ''
      mkdir "$out"
      ln -s "$target" "$out/link"
    ''
  ));
  directFile = pkgs.testers.testBuildFailure (configured {
    locations."/".file = {
      root = pkgs.writeText "single.txt" "One file";
      preprocess = false;
      relative = "index.html";
    };
  }).gateSource;
  missing = pkgs.testers.testBuildFailure
    (assets.checkedManifest (pack (pkgs.writeTextDir "index.html" "hello")) "missing.html");
  wordBoundary = pkgs.testers.testBuildFailure (configured {
    patterns = [
      {
        regex = "^/word\\b";
        returnStatus = 204;
      }
    ];
  }).gate;
in
pkgs.runCommand "gate-build-failure" { } ''
  grep -F 'FileNotFoundError' ${badLink "missing.html"}/testBuildFailure.log
  grep -F 'Directory cycle' ${badLink "."}/testBuildFailure.log
  grep -F 'Loop or too many' ${badLink "link"}/testBuildFailure.log
  grep -F 'Outside Gate asset closure' ${badLink "/run/other"}/testBuildFailure.log
  grep -F 'Outside Gate asset closure' ${badLink "../undeclared/asset"}/testBuildFailure.log
  grep -F 'file.preprocess = false requires a directory' ${directFile}/testBuildFailure.log
  grep -F 'must be an HTML asset' ${missing}/testBuildFailure.log
  log=${wordBoundary}/testBuildFailure.log
  grep -F 'Gate cannot compile the routes of virtual host "words.test"' "$log"
  grep -F 'word boundary' "$log"
  grep -F '^/word(?:[^A-Za-z0-9_]|$)' "$log"
  touch "$out"
''
