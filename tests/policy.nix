{ pkgs, module }:
let
  fixture = import ./groups.nix { inherit (pkgs) lib; };
  site = (pkgs.nixos {
    imports = [ module ../examples/localhost.nix ];
    services.gate = fixture.config;
  }).config.system.build.gateSource;
in pkgs.runCommand "gate-policy-comparison" {
  nativeBuildInputs = [ pkgs.rustc pkgs.stdenv.cc ];
} ''
  mkdir "$out"
  cp -r ${../gate-codegen/src/policy} policy
  cp ${../src/model.rs} model.rs
  cp ${site} site.rs
  cp ${./policy/driver.rs} driver.rs
  cp ${pkgs.writeText "cases.rs" fixture.rust} cases.rs
  cp ${pkgs.writeText "source.json" fixture.source} "$out/source.json"
  rustc --edition=2021 -Dwarnings driver.rs -o emit
  ./emit > native.rs
  rustc --edition=2021 -Dwarnings --cfg compare driver.rs -o compare
  ./compare > "$out/candidate.json"
  cp ${./policy/runner.rs} runner.rs
  rustc --edition=2021 -Dwarnings runner.rs -o runner
  ./runner > "$out/answers"
''
