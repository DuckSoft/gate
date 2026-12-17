# A disposable realm exercises a full authorization code flow without an
# administrator account or external services.
{ pkgs, module }:
let
  realm = pkgs.writeText "gate-realm.json" (builtins.toJSON {
    realm = "gate";
    enabled = true;
    groups = [ { name = "auditors"; } ];
    users = [ {
      username = "alex";
      firstName = "Alex";
      lastName = "Example";
      email = "alex@example.test";
      emailVerified = true;
      enabled = true;
      groups = [ "/auditors" ];
      credentials = [ { type = "password"; value = "fixture-only"; temporary = false; } ];
    } ];
    clients = [ {
      clientId = "gate";
      secret = "fixture-pass";
      redirectUris = [ "https://alternate.test:9446/_gate/oidc/callback" ];
      protocolMappers = [ {
        name = "teams";
        protocol = "openid-connect";
        protocolMapper = "oidc-group-membership-mapper";
        config = {
          "claim.name" = "teams";
          "full.path" = "false";
          "id.token.claim" = "false";
          "userinfo.token.claim" = "true";
        };
      } ];
    } ];
  });
in
pkgs.testers.runNixOSTest {
  name = "gate-keycloak";
  nodes.edge = { lib, ... }: {
    imports = [ (import ./login-node.nix { inherit pkgs module; }) ];
    virtualisation.cores = 2;
    systemd.services.keycloak = {
      wantedBy = [ "multi-user.target" ];
      after = [ "fixture.service" ];
      requires = [ "fixture.service" ];
      environment = {
        KC_HOME_DIR = "/run/keycloak";
        KC_CONF_DIR = "${pkgs.keycloak}/conf";
        KC_HOSTNAME = "https://id.test:9447";
        KC_HTTP_HOST = "127.0.0.1";
        KC_HTTPS_PORT = "9447";
        KC_HTTPS_CERTIFICATE_FILE = "/run/fixture/server.pem";
        KC_HTTPS_CERTIFICATE_KEY_FILE = "/run/fixture/server.key";
      };
      preStart = ''
        ln -s ${pkgs.keycloak}/{lib,providers,themes} /run/keycloak/
        mkdir -p /run/keycloak/data/import
        cp ${realm} /run/keycloak/data/import/gate-realm.json
      '';
      serviceConfig = {
        RuntimeDirectory = "keycloak";
        ExecStart = "${pkgs.keycloak}/bin/kc.sh start --optimized --import-realm";
      };
    };
    services.gate = {
      oidc.providers.real = {
        issuer = "https://id.test:9447/realms/gate";
        clientId = "gate";
        clientSecretFile = "/run/fixture/client-secret";
        scopes = [ "openid" "profile" ];
        claims = {
          given_name = { source = "idToken"; type = "string"; requiresScopes = [ "profile" ]; };
          teams = { source = "userInfo"; type = "stringList"; };
        };
      };
      accessPolicies.audit.oidc = {
        provider = "real";
        allow.all = [ { claim.given_name = "Alex"; } { claim.teams = "auditors"; } ];
      };
      accessPolicies.restricted.oidc = {
        provider = "real";
        allow.claim.teams = "admins";
      };
      virtualHosts."alternate.test" = {
        access = lib.mkForce "audit";
        locations."/restricted" = { access = "restricted"; returnStatus = 204; };
      };
    };
  };
  testScript = ''
    edge.start()
    edge.wait_for_unit("gate.service")
    edge.wait_for_open_port(9446)
    edge.wait_for_open_port(9447, timeout=90)
    edge.succeed("${pkgs.python3}/bin/python ${./keycloak.py}")
  '';
}
