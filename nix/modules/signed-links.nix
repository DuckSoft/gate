# services.gate.signedLinks supplies credentials for signed route URLs.
{ lib, cfg, gateLib, }:
let
  inherit (lib) types;
  inherit (gateLib) collection req privatePath opt ident rule mapRules;
in
{
  options.signedLinks = gateLib.section { title = "Signed links"; } (collection {
    secretFile = req privatePath "Absolute path outside the Nix store to a signing secret loaded by systemd.";
    format = opt (types.enum [
      "raw"
      "nginx-set"
    ]) "raw" "Read a raw secret or extract the secure link secret from an nginx set directive.";
  } "Named secrets for expiring download links. Select a key with the route's signedLink option.");

  checks = mapRules cfg.signedLinks (n: _: [ (rule (ident n) "signedLinks.${n} invalid name") ]);
}
