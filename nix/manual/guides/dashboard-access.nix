{ lib, ... }:
{
  services.gate.virtualHosts."app.example.net".access = lib.mkForce "audit";
}
