# Exercise discovery against a real provider using the same Gate build as login.
{ pkgs, module }:
pkgs.testers.runNixOSTest {
  name = "gate-kanidm";
  nodes.edge = {
    imports = [ (import ./login-node.nix { inherit pkgs module; }) ];
    systemd.services.shared-issuer.enable = false;
    systemd.services.kanidm = {
      after = [ "fixture.service" ];
      requires = [ "fixture.service" ];
      serviceConfig.SupplementaryGroups = [ "gate" ];
    };
    services.kanidm = {
      package = pkgs.kanidm_1_12;
      server.enable = true;
      server.settings = {
        domain = "id.test";
        origin = "https://id.test:9445";
        bindaddress = "127.0.0.1:9445";
        tls_chain = "/run/fixture/server.pem";
        tls_key = "/run/fixture/server.key";
      };
      provision = {
        enable = true;
        groups.gate-users = { };
        systems.oauth2.gate = {
          displayName = "Gate";
          originUrl = "https://central.test:9443/oauth2/callback";
          originLanding = "https://shared.test:9443/";
          scopeMaps.gate-users = [ "openid" "profile" "email" ];
        };
      };
    };
  };
  testScript = ''
    import json
    from urllib.parse import parse_qs, urlsplit

    edge.start()
    edge.wait_for_unit("kanidm.service")
    edge.wait_for_unit("gate.service")
    edge.wait_for_open_port(9443)
    curl = "curl -fsS --cacert /run/fixture/ca.pem "
    issuer = "https://id.test:9445/oauth2/openid/gate"
    with subtest("Kanidm discovery and Gate's authorization request"):
        metadata = json.loads(edge.succeed(curl + issuer + "/.well-known/openid-configuration"))
        assert metadata["issuer"] == issuer
        redirect = edge.succeed(curl + "-o /dev/null -w '%{redirect_url}' https://shared.test:9443/_gate/oidc/start")
        assert redirect.partition("?")[0] == metadata["authorization_endpoint"]
        query = parse_qs(urlsplit(redirect).query)
        assert query["client_id"] == ["gate"]
        assert query["redirect_uri"] == ["https://central.test:9443/oauth2/callback"]
        assert query["response_type"] == ["code"]
        assert query["code_challenge_method"] == ["S256"]
        assert "openid" in query["scope"][0].split()
        for field in ["state", "nonce", "code_challenge"]:
            assert len(query[field]) == 1
  '';
}
