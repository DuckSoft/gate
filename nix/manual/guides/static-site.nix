{ pkgs, ... }:
let
  site = pkgs.linkFarm "docs" [
    {
      name = "index.html";
      path = pkgs.writeText "index.html" ''
        <!doctype html>
        <title>Field notes</title>
        <h1>Field notes</h1>
        <a href="notes.txt">Read the notes</a>
      '';
    }
    {
      name = "notes.txt";
      path = pkgs.writeText "notes.txt" (
        builtins.concatStringsSep "\n" (builtins.genList (i: "Observation ${toString i}") 200)
      );
    }
  ];
in
{
  services.gate.virtualHosts.localhost.locations."/docs".file.root = site;
}
