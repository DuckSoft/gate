{ pkgs, module }:
let
  page = pkgs.writeText "page" (builtins.concatStringsSep "" (builtins.genList (_: "gate") 2000));
  frontend = pkgs.runCommand "gate-frontend" { } ''
    mkdir -p "$out/sub"
    ln -s ${page} "$out/index.html"
    ln -s sub "$out/alias"
    echo 'hello' > "$out/sub/hello world.js"
  '';
in
pkgs.testers.runNixOSTest {
  name = "gate-service";
  nodes.edge = { lib, ... }: {
    imports = [ module ];
    virtualisation.memorySize = 1024;
    virtualisation.cores = 2;
    # Remove the second address later to exercise a failed listener startup.
    networking.interfaces.lo.ipv4.addresses = [ { address = "192.0.2.10"; prefixLength = 32; } ];
    systemd.services.gate.serviceConfig.Restart = lib.mkForce "no";
    systemd.services.gate.serviceConfig.LimitNOFILE = 128;
    # No wantedBy on either unit. Only Gate pulls in the socket.
    systemd.sockets.reports.socketConfig = {
      ListenStream = "/run/gate-reports.sock";
      SocketGroup = "gate";
      SocketMode = "0660";
      Service = "cold-web.service";
      RemoveOnStop = true;
    };
    systemd.services.cold-web.serviceConfig = {
      DynamicUser = true;
      ExecStart = "${pkgs.python3}/bin/python ${./activated.py}";
    };
    services.gate = {
      enable = true;
      defaults.metrics.granularity.requests = "host";
      defaults.listener.http1IdleTimeout = "2s";
      listeners.test = {
        addresses = [ "127.0.0.1" ];
        port = 8099;
        compressionLevel = 5;
        protocol = "http";
      };
      listeners.other = {
        addresses = [ "192.0.2.10" ];
        port = 8101;
        protocol = "http";
      };
      virtualHosts."other.test" = {
        publicOrigin = "http://other.test:8101";
        listeners = [ "other" ];
        access = "public";
        locations."/".returnStatus = 204;
        locations."/work".metrics = {
          include = [ "activity" "upstreams" ];
          allowAnonymousRemote = true;
        };
      };
      upstreams.app.keepaliveTimeout = "2s";
      upstreams.reports = {
        endpoints = [ { systemdSocket = "reports"; } ];
        ioTimeout = "10s";
      };
      upstreams.long = {
        endpoints = [ { address = "127.0.0.1"; port = 8100; } ];
        keepaliveTimeout = "2s";
      };
      upstreams.burst.endpoints = [ { address = "127.0.0.1"; port = 8100; } ];
      upstreams.app.ioTimeout = "2s";
      upstreams.app.endpoints = [
        {
          address = "localhost";
          port = 8100;
        }
      ];
      virtualHosts."edge.test" = {
        publicOrigin = "http://edge.test:8099";
        listeners = [ "test" ];
        access = "public";
        # Neither /ap nor /ap/... needs a corresponding literal location.
        routing.tablePrefixes = [ "/docs/special" "/ap" "/docs" ];
        locations."/pub".file = {
          root = frontend;
          encodings = [ "br" "gzip" "zstd" ];
          fallback = "index.html";
        };
        locations."/start" = {
          match = "exact";
          file.root = frontend;
        };
        locations."/one".file.root = pkgs.writeText "example.txt" "hello";
        locations."/template".file = { root = frontend; relative = "index.html"; };
        locations."/original".file = { root = frontend; encodings = [ ]; };
        locations."/direct" = {
          match = "exact";
          file = { root = frontend; preprocess = false; relative = "sub/hello world.js"; };
          clientNetworks = [ "127.0.0.1/32" ];
        };
        locations."/private" = {
          clientNetworks = [ "192.0.2.0/24" ];
          file.root = frontend;
        };
        locations."/metrics".metrics = { };
        locations."/detail".metrics.inheritDefaults = false;
        locations."/subset".metrics = {
          virtualHosts = [ "words.test" ];
          granularity.requests = "global";
          include = [ "requests" ];
        };
        locations."/".proxyTo = "app";
        locations."/wake".proxyTo = "reports";
        locations."/burst".proxyTo = "burst";
        locations."/active".proxyTo = "long";
        locations."/café" = { proxyTo = "app"; stripPrefix = true; };
        locations."/api".returnStatus = 410;
        locations."/docs" = { returnStatus = 410; };
        locations."/docs/api" = { returnStatus = 400; };
        locations."/docs/api/" = { returnStatus = 409; };
        locations."/docs/pages/" = {
          returnStatus = 418;
          excludePrefix = [ "/docs/pages/raw" ];
        };
        locations."/docs/special/fixed" = { match = "exact"; returnStatus = 204; };
        locations."/docs/special/pass" = {
          match = "exact";
          returnStatus = 410;
          excludePrefix = [ "/docs/special/pass" ];
        };
        patterns = [
          { regex = "^/docs/special/([a-z]+)$"; redirect.target = "/first/$1"; }
          { regex = "^/docs/special/"; returnStatus = 409; }
          { regex = "^/(ap|api)(/item)?$"; redirect.target = "/picked/$1$2"; }
          { regex = "^(/docs/cache.*)(/.*)$"; redirect.target = "/split$1"; }
          { regex = "^/docs/(?P<product>[a-z]+)/([0-9]+)(/detail)?$"; redirect.target = "/item/$product/$2$3"; }
        ];
        locations."/health" = {
          match = "exact";
          returnStatus = 204;
          clientNetworks = [ "127.0.0.0/8" ];
        };
        locations."/other-network" = {
          clientNetworks = [ "192.0.2.0/24" ];
          returnStatus = 204;
        };
      };
      virtualHosts."patterns.test" = {
        publicOrigin = "http://patterns.test:8099";
        listeners = [ "test" ];
        access = "public";
        routing.tablePrefixes = [ "/" ];
        patterns = [
          { regex = "^/only$"; returnStatus = 204; }
          { regex = "^/choose/(abc|a)"; redirect.target = "/saved/$1"; }
          { regex = "^/escaped$"; redirect.target = "/literal/$$1"; }
        ];
      };
      virtualHosts."words.test" = {
        publicOrigin = "http://words.test:8099";
        listeners = [ "test" ];
        access = "public";
        # A spelled-out word boundary; \b itself fails the build.
        patterns = [
          { regex = "^/word(?:[^A-Za-z0-9_]|$)"; returnStatus = 204; }
          { regex = "^/word"; returnStatus = 410; }
        ];
        # Non-ASCII literals match the percent-encoded request path.
        locations."/café" = { match = "exact"; returnStatus = 418; };
      };
    };
    systemd.services.backend = {
      wantedBy = [ "multi-user.target" ];
      serviceConfig.ExecStart = "${pkgs.python3}/bin/python ${./backend.py}";
    };
  };
  testScript = ''
    edge.start()
    edge.wait_for_unit("gate.service")
    # Count workers before any requests can start blocking helper threads.
    pid = edge.succeed("systemctl show gate -p MainPID --value").strip()
    workers = edge.succeed(f"grep -hx 'Gate ingress' /proc/{pid}/task/*/comm")
    assert len(workers.splitlines()) == 2, workers
    inventory = edge.succeed(f"/proc/{pid}/exe describe")
    for host, mode in [("edge", "table /ap /docs /docs/special"), ("other", "native"), ("patterns", "table /"), ("words", "native")]:
        assert f"host {host}.test http://{host}.test:" in inventory
        assert inventory.split(f"host {host}.test ", 1)[1].splitlines()[1] == f"  routing {mode}", inventory
    edge.wait_for_open_port(8099)
    edge.wait_for_open_port(8100)
    with subtest("idle HTTP/1 clients release descriptors and active connections renew"):
        edge.succeed(f"${pkgs.python3}/bin/python ${./keepalive.py} {pid}", timeout=30)
    with subtest("immutable assets on a compression-enabled listener"):
        edge.succeed("${pkgs.python3}/bin/python ${./assets.py}")
    base = "curl -sS --resolve edge.test:8099:127.0.0.1 http://edge.test:8099"
    # Observe test from the other listener so the scrape has its own gauges.
    def work():
        text = edge.succeed("curl -fsS -H 'Host: other.test:8101' http://192.0.2.10:8101/work")
        assert "gate_requests_total" not in text
        return {line.split()[0]: float(line.split()[1]) for line in text.splitlines() if not line.startswith("#")}

    pending = 'gate_upstream_requests_in_flight{pool="app"}'
    clients = 'gate_downstream_connections_active{listener="test",transport="tcp"}'
    requests = 'gate_requests_in_flight{listener="test"}'
    headers = 'gate_upstream_response_header_duration_seconds_count{pool="app"}'
    timeouts = 'gate_upstream_timeouts_total{pool="app",phase="read"}'
    reused = 'gate_upstream_checkouts_total{pool="app",kind="reused"}'
    assert work()['gate_requests_in_flight{listener="other"}'] == 1
    assert edge.succeed(base + "/") == "from backend"
    assert edge.succeed(base + "/caf%C3%A9") == "from backend"
    assert edge.succeed(base + "/caf%c3%a9/unavailable -o /dev/null -w '%{http_code}'") == "503"
    assert edge.succeed(base + "/health -o /dev/null -w '%{http_code}'") == "204"
    assert edge.succeed("curl -s http://127.0.0.1:8099/ -o /dev/null -w '%{http_code}'") == "421"
    with subtest("metrics projections share counters and restrict hosts before aggregation"):
        detail = edge.succeed(base + "/detail")
        def health_count(text):
            return int(next(line.split()[-1] for line in text.splitlines()
                            if 'route="exact:/health",status_class="2xx"}' in line))
        edge.succeed(base + "/health")
        assert health_count(edge.succeed(base + "/detail")) == health_count(detail) + 1
        metrics = edge.succeed(base + "/metrics")
        assert "route=" not in metrics and "gate_upstream_requests_total" in metrics
        assert 'gate_request_duration_seconds_count{listener="test",host="edge.test"}' in metrics
        assert 'gate_upstream_requests_total{pool="app",outcome="response"}' in metrics
        assert edge.succeed(base + "/metrics -o /dev/null -w '%{http_code}' -X POST") == "405"
        assert edge.succeed(base + "/metrics/ -o /dev/null -w '%{http_code}'") == "404"
        assert edge.succeed(base + "/subset").count("gate_requests_total{") == 6
        edge.succeed("curl -sS --resolve words.test:8099:127.0.0.1 http://words.test:8099/caf%C3%A9")
        subset = edge.succeed(base + "/subset")
        assert 'gate_requests_total{status_class="4xx"} 1' in subset, subset
        assert "edge.test" not in subset and "gate_upstream" not in subset and "duration" not in subset
        assert "gate_requests_in_flight" not in subset and "gate_downstream" not in subset
    for path, expected in [
        ("/docs", "410"), ("/docs/pages/item", "418"), ("/docs/pages", "410"),
        ("/docs/pages/raw/item", "410"), ("/docs-extra", "404"),
        ("/docs/api", "400"), ("/docs/api/", "409"), ("/docs/api/item", "409"),
        ("/docs/apiary", "410"), ("/other-network", "403"),
        ("/docs/special/fixed", "204"), ("/docs/special/123", "409"),
    ]:
        assert edge.succeed(base + path + " -o /dev/null -w '%{http_code}'") == expected, path
    assert edge.succeed(base + "/docs/special/pass -o /dev/null -w '%{redirect_url}'") == "http://edge.test:8099/first/pass"
    for path in ["/ap", "/ap/item", "/api", "/api/item"]:
        redirect = edge.succeed(base + path + " -o /dev/null -w '%{redirect_url}'")
        assert redirect == "http://edge.test:8099/picked" + path, redirect
    query = "?tag=one&tag=two&empty=&q=a%26b"
    location = edge.succeed(base + "/ap/item'" + query + "' -o /dev/null -w '%header{location}'")
    assert location == "/picked/ap/item" + query, location
    for path, target in [
        ("/docs/cache/a/b.json", "/split/docs/cache/a"),
        ("/docs/staples/314", "/item/staples/314"),
        ("/docs/staples/314/detail", "/item/staples/314/detail"),
    ]:
        location = edge.succeed(base + path + "'" + query + "' -o /dev/null -w '%header{location}'")
        assert location == target + query, location
    assert edge.succeed(base + "/api/other -o /dev/null -w '%{http_code}'") == "410"
    assert edge.succeed(base + "/ap/other -o /dev/null -w '%{http_code}'") == "404"
    words = "curl -sS -H 'Host: words.test:8099' -o /dev/null -w '%{http_code}' http://127.0.0.1:8099"
    assert edge.succeed(words + "/word/one") == "204"
    assert edge.succeed(words + "/word") == "204"
    assert edge.succeed(words + "/words") == "410"
    assert edge.succeed(words + "/caf%C3%A9") == "418"
    assert edge.succeed(words + "/caf%c3%a9") == "418"
    assert edge.succeed(words + "/caf%C3%A9x") == "404"
    patterns = "curl -sS -H 'Host: PATTERNS.test:8099' -o /dev/null -w '%{http_code}' http://127.0.0.1:8099"
    assert edge.succeed(patterns + "/only") == "204"
    assert edge.succeed(patterns + "/health") == "404"
    for path, target in [("/choose/abx", "/saved/a"), ("/choose/abc", "/saved/abc"), ("/escaped", "/literal/$1")]:
        assert edge.succeed(patterns + path + " -w '%header{location}'") == target
    other = "curl -sS -o /dev/null -w '%{http_code}' http://192.0.2.10:8101/"
    assert edge.succeed(other + " -H 'Host: other.test:8101'") == "204"
    assert edge.succeed(other + " -H 'Host: edge.test:8099'") == "421"
    assert edge.succeed("curl -sS -H 'Host: other.test:8101' -o /dev/null -w '%{http_code}' http://127.0.0.1:8099/") == "421"
    with subtest("upstream keepalive expires only between requests"):
        sockets = "ss -Hnt state established 'sport = :8100'"
        peer = edge.succeed(base + "/peer")
        before = work()
        assert peer.isdigit() and edge.succeed(base + "/peer") == peer
        after = work()
        assert after[reused] == before[reused] + 1
        assert after[headers] == before[headers] + 1
        # Count the backend side specifically so a fresh request cannot hide a retained socket.
        assert edge.succeed(sockets).strip()
        edge.wait_until_succeeds(f'test -z "$({sockets})"', timeout=10)
        assert edge.succeed(base + "/active --max-time 10").isdigit()
    with subtest("concurrent requests share the upstream idle socket budget"):
        # The backend barrier requires all 20 requests to be active before any finishes.
        edge.succeed("seq 20 | xargs -P20 -I@ " + base + "/burst --fail --max-time 40 -o /tmp/burst-@")
        replies = edge.succeed("awk '1' /tmp/burst-*").split()
        assert len(set(replies)) == 20 and all(p.isdigit() for p in replies), replies
        # 128 descriptors / 4 / 2 listener connectors = 16 retained per connector.
        edge.wait_until_succeeds(f'test "$({sockets} | wc -l)" -le 16', timeout=5)
        assert edge.succeed(sockets).strip()
    def backend_status(path, args=""):
        return edge.succeed(base + path + " --max-time 10 -o /dev/null -w '%{http_code}' " + args)

    with subtest("socket activation queues cold requests and wakes again after idle exit"):
        edge.wait_for_unit("reports.socket")
        inactive = "test $(systemctl show -p ActiveState --value cold-web.service) = inactive"
        edge.succeed(inactive)
        replies = edge.succeed(base + "/wake/'[1-8]' --parallel --parallel-max 8 --fail --max-time 10").splitlines()
        assert len(replies) == 8 and len(set(replies)) == 1 and replies[0], replies
        assert work()['gate_upstream_response_header_duration_seconds_count{pool="reports"}'] == 8
        edge.wait_until_succeeds(inactive, timeout=15)
        assert edge.succeed(base + "/wake --fail --max-time 10").strip() != replies[0]
        edge.wait_until_succeeds(inactive, timeout=15)
        edge.succeed("systemctl stop reports.socket")
        assert backend_status("/wake") == "502"
        assert edge.succeed(base + "/") == "from backend"
        edge.succeed("systemctl start reports.socket")
        assert backend_status("/wake") == "200"
        assert edge.succeed("systemctl show gate -p MainPID --value").strip() == pid

    with subtest("upstream failure and recovery without restarting Gate"):
        assert backend_status("/unavailable") == "503"
        edge.succeed("systemctl stop backend")
        edge.wait_for_closed_port(8100)
        assert backend_status("/") == "502"
        assert edge.succeed(base + "/health -o /dev/null -w '%{http_code}'") == "204"
        edge.succeed("systemctl start backend")
        edge.wait_for_open_port(8100)
        assert edge.succeed(base + "/") == "from backend"

    with subtest("stalled upstream times out while unrelated requests succeed"):
        before = work()
        edge.succeed(
            "systemd-run --unit=stall --property=StandardOutput=file:/tmp/result "
            + base + "/stall --max-time 10 -o /dev/null -w '%{http_code} %{time_total}'"
        )
        edge.wait_for_file("/run/stalled")
        during = work()
        assert during[clients] == during[requests] == during[pending] == 1
        assert during[headers] == before[headers]
        assert edge.succeed(base + "/ --max-time 5") == "from backend"
        edge.succeed("test ! -s /tmp/result")
        edge.wait_until_succeeds("test -s /tmp/result", timeout=15)
        status_code, elapsed = edge.succeed("cat /tmp/result").split()
        assert status_code == "502" and 1.8 <= float(elapsed) < 10, (status_code, elapsed)
        after = work()
        assert after[timeouts] == before[timeouts] + 1
        assert after[headers] == before[headers] + 1  # only the successful concurrent request
        assert after[clients] == after[requests] == after[pending] == 0
        assert edge.succeed(base + "/") == "from backend"

    with subtest("no replay after backend accepted a POST"):
        assert backend_status("/submit", "-d once") == "502"
        assert edge.succeed("cat /run/deliveries") == "once\n"
        assert edge.succeed(base + "/") == "from backend"
        assert edge.succeed("systemctl show gate -p MainPID --value").strip() == pid

    edge.succeed("systemctl reload gate")
    edge.succeed("systemctl stop gate")
    assert edge.succeed("systemctl show gate -p Result --value").strip() == "success"
    edge.wait_for_closed_port(8099)
    edge.wait_for_closed_port(8101, addr="192.0.2.10")

    # Fail before the readiness timeout even when the other socket can bind.
    edge.succeed("ip addr del 192.0.2.10/32 dev lo")
    edge.fail("systemctl start gate", timeout=15)
    edge.succeed("journalctl -u gate --no-pager | grep -F 'listener task failed'")
    edge.wait_for_closed_port(8099)
    edge.succeed("ip addr add 192.0.2.10/32 dev lo", "systemctl start gate")
    assert edge.succeed(base + "/") == "from backend"
    assert edge.succeed(other + " -H 'Host: other.test:8101'") == "204"
  '';
}
