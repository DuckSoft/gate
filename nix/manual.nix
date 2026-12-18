{ pkgs, optionsJSON, revision }:
pkgs.buildNpmPackage {
  pname = "gate-manual";
  version = "1";
  src = ../website;
  nodejs = pkgs.nodejs_24;
  npmDepsHash = "sha256-2crUwyd0Pi35HeTIrRe+l12IJaQIIfTHTxIT8PzoA0g=";
  GATE_OPTIONS = optionsJSON;
  GATE_TDFA_SPEC = ../docs/tdfa-spec.md;
  GATE_REVISION = revision;
  ASTRO_TELEMETRY_DISABLED = "1";
  PAGEFIND_BINARY_PATH = pkgs.lib.getExe pkgs.pagefind;
  installPhase = ''
    runHook preInstall
    cp -r dist "$out"
    runHook postInstall
  '';
}
