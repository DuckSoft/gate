# Each fixture supplies only the surroundings of the displayed module.
# Use real NixOS options, including the network and ACME modules, offline.
let
  listener = ../modules/listeners/example.nix;
  pool = ../modules/upstreams/example.nix;
  site = ../modules/virtual-hosts/example.nix;
  provider = ../modules/oidc/example.nix;
  localHost = name: {
    listeners = [ name ];
    publicOrigin = "http://localhost:8080";
    access = "public";
  };
  local = name: {
    services.gate.virtualHosts.localhost = localHost name // {
      locations."/".returnStatus = 204;
    };
  };
  https = name: {
    listeners = [ "tls" ];
    publicOrigin = "https://" + name;
    locations."/".returnStatus = 204;
  };
  files = {
    fullchainFile = "/run/secrets/fullchain.pem";
    keyFile = "/run/secrets/key.pem";
  };
  tls.services.gate.listeners.tls = {
    addresses = [ "127.0.0.1" ];
    port = 443;
    protocol = "https";
  };
  app = access: {
    services.gate.virtualHosts."app.example.net" = https "app.example.net" // {
      inherit access;
      tls.files = files;
    };
  };
  login.services.gate.accessPolicies.login.oidc.provider = "company";
  teams.services.gate.oidc.providers.company = {
    scopes = [ "openid" "teams" ];
    claims.teams = {
      source = "userInfo";
      type = "stringList";
      requiresScopes = [ "teams" ];
    };
  };
  nebulaNetwork = name: {
    enable = true;
    tun.device = name;
    ca = "/run/nebula/ca.crt";
    cert = "/run/nebula/node.crt";
    key = "/run/nebula/node.key";
  };
in
rec {
  complete = [ ];
  localSite = [ ../../examples/localhost.nix ];
  basic = [ listener (local "local") ];
  reports = basic ++ [ { services.gate.upstreams.reports.endpoints = [ { unix = "/run/reports.sock"; } ]; } ];
  host = [ (local "local") ];
  device = [ (local "internal") ];
  nebula = [
    (local "labWeb")
    { services.nebula.networks = { lab = nebulaNetwork "nebula0"; office = nebulaNetwork "nebula1"; }; }
  ];
  frontend = [ listener pool ];
  routes = frontend ++ [ { services.gate.virtualHosts.localhost = localHost "local"; } ];
  proxy = [ listener site ];
  proxySite = proxy ++ [ pool ];
  acme = [
    tls
    {
      services.gate.virtualHosts."app.example.net" = https "app.example.net" // { access = "public"; };
      security.acme.certs."app.example.net".dnsProvider = "cloudflare";
    }
  ];
  loginSite = [ tls (app "login") login ];
  client = loginSite ++ [ provider ];
  callback = client ++ [ {
    services.gate.virtualHosts."login.example.net" = https "login.example.net" // {
      access = "public";
      tls.files = files;
    };
  } ];
  policy = [ tls (app "login") provider ];
  policyDashboard = [
    tls pool provider teams
    {
      services.gate.virtualHosts."app.example.net" = {
        listeners = [ "tls" ];
        publicOrigin = "https://app.example.net";
        tls.files = files;
        locations."/".proxyTo = "dashboard";
      };
    }
  ];
  audit = [ tls (app "audit") ];
  claims = audit ++ [ provider teams ];
  selector = claims ++ [ { services.gate.accessPolicies.audit.oidc.provider = "company"; } ];
  external = [ tls (app "external") ];
  httpsExample = [ ../../examples/https.nix ];
  httpsWithClaims = httpsExample ++ [ ../../examples/claims.nix ];
  multiRoleCallback = [
    ../../example-proxy.nix
    {
      services.gate.virtualHosts."login.example.net" = {
        publicOrigin = "https://login.example.net";
        listeners = [ "http" "https" ];
        forceSSL = true;
        tls.files = files;
        access = "public";
        locations."/".returnStatus = 204;
      };
    }
  ];
}
