{ pkgs, module }:
pkgs.testers.runNixOSTest {
  name = "gate-http01";
  meta.timeout = 300;
  nodes.acme.imports = [ (pkgs.path + "/nixos/tests/common/acme/server") ];
  nodes.client = {
    imports = [ module (pkgs.path + "/nixos/tests/common/acme/client") ];
    services.gate = {
      enable = true;
      listeners.http = {
        protocol = "http";
        addresses = [ "0.0.0.0" "::" ];
        port = 80;
        openFirewall = true;
      };
      listeners.https = {
        protocol = "https";
        addresses = [ "127.0.0.1" ];
        port = 443;
      };
      virtualHosts."app.example.test" = {
        publicOrigin = "https://app.example.test";
        listeners = [ "http" "https" ];
        serverAliases = [ "www.example.test" ];
        access = "public";
        forceSSL = true;
        tls.enableACME = true;
        tls.trustBundleFile = "/run/pebble-root.pem";
        locations."/".returnStatus = 204;
      };
    };
  };
  testScript = ''
    import shlex
    acme.start()
    acme.wait_for_open_port(15000)
    client.start()
    client.wait_for_open_port(80)
    root = acme.succeed("curl -ksSf https://localhost:15000/roots/0")
    client.succeed("printf '%s' " + shlex.quote(root) + " > /run/pebble-root.pem")
    client.wait_until_succeeds("test -e /var/lib/acme/app.example.test/acme-success && systemctl reload gate", timeout=180)
    http = "curl -sS -o /dev/null -w '%{http_code}' --resolve app.example.test:80:127.0.0.1 http://app.example.test"
    assert client.succeed(http + "/") == "308"
    assert client.succeed(http + "/.well-known/acme-challenge/missing") == "404"
    assert client.succeed(http + "/.well-known/acme-challenge/other/file") == "404"
    for name, status in [("app.example.test", "204"), ("www.example.test", "308")]:
        assert client.succeed("curl -sS -o /dev/null -w '%{http_code}' --cacert /run/pebble-root.pem --resolve " + name + ":443:127.0.0.1 https://" + name + "/") == status
  '';
}
