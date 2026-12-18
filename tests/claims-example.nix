# Evaluate the exact module shown on the Claims page in a protected site.
{
  imports = [ ../examples/claims.nix ];
  services.gate = {
    enable = true;
    listeners.tls = {
      addresses = [ "127.0.0.1" ];
      port = 443;
      protocol = "https";
    };
    virtualHosts."app.example.net" = {
      listeners = [ "tls" ];
      publicOrigin = "https://app.example.net";
      tls.files = {
        fullchainFile = "/run/secrets/fullchain.pem";
        keyFile = "/run/secrets/key.pem";
      };
      access = "audit";
      locations."/".returnStatus = 204;
    };
  };
}
