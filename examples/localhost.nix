# A first site with no backend, credentials or firewall changes.
{ pkgs, ... }:
{
  services.gate = {
    enable = true;

    listeners.local = {
      addresses = [ "127.0.0.1" ];
      port = 8080;
      protocol = "http";
    };

    virtualHosts.localhost = {
      publicOrigin = "http://localhost:8080";
      listeners = [ "local" ];
      access = "public";

      locations."/" = {
        match = "exact";
        file = {
          root = toString (pkgs.writeTextDir "hello.txt" "Hello from Gate!\n");
          relative = "hello.txt";
        };
      };
      locations."/healthz" = {
        match = "exact";
        returnStatus = 204;
      };
    };
  };
}
