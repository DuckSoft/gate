{ pkgs, module }:
let
  fixture = import ./groups.nix { inherit (pkgs) lib; };
  configure = extra: (pkgs.nixos {
    imports = [ module ../examples/localhost.nix extra ];
  }).config;
  fixtureSite = configure { services.gate = fixture.config; };
  example = configure ../verification/aeneas/site.nix;
  empty = configure { };
  emit = config: dest: let
    source = pkgs.writeText "source.json" (import ../verification/source.nix {
      inherit (pkgs) lib;
      cfg = config.services.gate;
    });
  in ''
    mkdir -p "${dest}"
    ln -sfn ${config.system.build.gateSource} site.rs
    cp ${source} "${dest}/source.json"
    rustc --edition=2021 -Dwarnings driver.rs -o emit
    ./emit > "${dest}/policies.rs"
  '';
in pkgs.runCommand "gate-policy-comparison" {
  nativeBuildInputs = [ pkgs.rustc pkgs.stdenv.cc ];
} ''
  mkdir "$out"
  cp -r ${../gate-codegen/src/policy} policy
  cp ${../gate-codegen/src/source.rs} source.rs
  cp ${../src/model.rs} model.rs
  cp ${./policy/driver.rs} driver.rs
  cp ${pkgs.writeText "cases.rs" fixture.rust} cases.rs
  ${emit empty "$out/empty"}
  ${emit example "$out/example"}
  ${emit fixtureSite "$out"}
  cp ${../src/policy.rs} native.rs
  export OUT_DIR="$out"
  rustc --edition=2021 -Dwarnings --cfg compare driver.rs -o compare
  ./compare > "$out/candidate.json"
  cp ${./policy/runner.rs} runner.rs
  rustc --edition=2021 -Dwarnings runner.rs -o runner
  ./runner > "$out/answers"
''
