{ pkgs, ... }:
let
  site = pkgs.writeTextDir "index.html" "<h1>Welcome</h1>";
in
{
  services.gate.virtualHosts.localhost.locations = {
    "/docs" = { proxyTo = "dashboard"; };
    "/api" = {
      proxyTo = "dashboard";
      rewrite = {
        stripPrefix = true;
        query = {
          remove = [ "utm_source" ];
          set.format = "json";
        };
        headers = {
          remove = [ "Cookie" ];
          set."X-Tenant" = "docs";
        };
      };
    };
    "/ready" = { match = "exact"; returnStatus = 204; };
    "/legacy" = { redirect.target = "/docs"; };
    "/app".file = { root = site; fallback = "index.html"; };
    "/direct" = {
      match = "exact";
      file = { root = site; preprocess = false; relative = "index.html"; };
    };
    "/version".file.root = pkgs.writeText "version.txt" "1.0";
    "/manual" = { file = { root = "/srv/docs"; relative = "index.html"; }; };
  };
}
