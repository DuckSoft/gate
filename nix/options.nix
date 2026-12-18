{ pkgs, module }:
let
  inherit (pkgs) lib;
  system = pkgs.nixos { imports = [ module ]; };
  reference = pkgs.nixosOptionsDoc {
    options.services.gate = system.options.services.gate;
    # Keep machine-specific store paths out of the published reference.
    transformOptions = option: option // { declarations = [ ]; };
  };
  manual = import ./manual/sections.nix { inherit lib system; };
in
{
  json = pkgs.writeText "gate-options.json" (
    builtins.toJSON (manual // {
      schemaVersion = 2;
      options = reference.optionsNix;
    })
  );

  markdown = pkgs.runCommand "gate-options.md" { } ''
    echo '# Gate module options' > "$out"
    echo >> "$out"
    echo 'Generated from [the NixOS module](../nix/module.nix). Browse the [module outline](README.md#module-outline) or [try an example](README.md#examples).' >> "$out"
    echo >> "$out"
    # Collapse extra blank lines between paragraphs in the CommonMark output.
    awk 'NF { if (blank && printed) print ""; print; printed=1; blank=0; next } { blank=1 }' \
      ${reference.optionsCommonMark} >> "$out"
  '';
}
