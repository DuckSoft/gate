{ pkgs, craneLib, src, spec, module }:
let
  example = (pkgs.nixos {
    imports = [ module ../../examples/https.nix ../../nix/manual/guides/routing-and-downloads.nix ];
    services.gate.virtualHosts."files.example.net".routing.tablePrefixes = [ "/docs" ];
  }).config.system.build.gateSource;
  fixtures = craneLib.mkCargoDerivation {
    inherit src;
    pname = "gate-tdfa-fixtures";
    cargoArtifacts = null;
    doInstallCargoArtifacts = false;
    buildPhaseCargoCommand = ''
      export GATE_TDFA_FIXTURES="$PWD/fixtures"
      cargo test --locked -p gate-codegen --lib tagged::tests::emitted_ -- --include-ignored

      # Exercise the configured build script without rebuilding the daemon.
      cp ${example} src/site.rs
      cargo build --locked -p gate-codegen --target-dir target
      rustc --edition=2021 -L dependency=target/debug/deps \
        --extern gate_codegen=target/debug/libgate_codegen.rlib build.rs -o generate
      mkdir generated fixtures/site
      OUT_DIR="$PWD/generated" GATE_TDFA_DIR="$PWD/fixtures/site" ./generate
      grep -qx plain fixtures/site/hosts
      grep -qx tagged fixtures/site/hosts
    '';
    installPhaseCommand = "cp -r fixtures $out";
  };
in
pkgs.runCommand "gate-tdfa-proof" {
  nativeBuildInputs = [ pkgs.lean4 pkgs.python3 pkgs.rustc pkgs.stdenv.cc ];
} ''
  set -o pipefail
  mkdir valid invalid
  python3 -B ${./tools}/certify.py ${fixtures} valid
  python3 -B ${./tools}/mutations.py ${fixtures} invalid
  rustc --edition=2021 invalid/witness.rs -o witness
  ./witness
  export LEAN_PATH=.:${spec}
  cp ${./Check.lean} Check.lean
  lean -DwarningAsError=true -o Check.olean Check.lean
  echo 'import Check' > Main.lean
  lean --run Main.lean accept valid/*.json | tee "$out"
  lean --run Main.lean reject invalid/*.json | tee -a "$out"
  cp ${./Kernel.lean} Kernel.lean
  lean -DwarningAsError=true -o Kernel.olean Kernel.lean | tee -a "$out"
  leanchecker Kernel
  mkdir site
  cp ${fixtures}/site/* site/
  python3 -B ${./tools}/site.py site Main.lean 2 | tee -a "$out"
  head -n1 site/hosts > truncated
  mv truncated site/hosts
  if python3 -B ${./tools}/site.py site Main.lean 2 2> failure; then
    echo 'Unexpected acceptance of an incomplete host list' >&2
    exit 1
  fi
  grep -q 'host count differs from Nix' failure
''
