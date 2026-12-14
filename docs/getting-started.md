# Getting started with Gate

Start with a page on `http://localhost:8080`. Gate will serve a small text
file and answer a health check. You need an existing NixOS flake and a free
loopback port. This example leaves the firewall unchanged.

## 1. Import the module

Add the Gate input and the two module entries to your flake. Keep your
existing host name, architecture, nixpkgs input and other modules. The
example calls the host `web`.

```nix
{
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  inputs.gate = {
    url = "github:peigongdsd/gate";
    inputs.nixpkgs.follows = "nixpkgs";
  };

  outputs = { nixpkgs, gate, ... }: {
    nixosConfigurations.web = nixpkgs.lib.nixosSystem {
      system = "x86_64-linux";
      modules = [
        ./configuration.nix
        gate.nixosModules.gate
        ./proxy.nix
      ];
    };
  };
}
```

## 2. Add your first site

Create `proxy.nix` alongside `flake.nix` with the following contents.

```nix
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
```

The listener binds to `127.0.0.1:8080`. The virtual host selects that listener
by name and declares two exact paths. Gate serves a file at `/` and returns
an empty 204 response at `/healthz`.

If your flake is in Git, run `git add proxy.nix` so Nix can see it.

## 3. Inspect the build

Replace `web` with your configuration name. These commands build the proxy
and print its compiled routes without starting a service.

```sh
nix build .#nixosConfigurations.web.config.system.build.gate
./result/bin/gate describe
```

Look for the listener, the hostname and both exact routes.

```text
listener local ["127.0.0.1:8080"] Any
host localhost http://localhost:8080
  routing native
  exact / -> file /nix/store/…-hello.txt [public]
  exact /healthz -> return 204 [public]
```

## 4. Switch and check the site

When you are ready to activate the system configuration, switch using your
usual NixOS workflow. For the example host, run the following commands
from the flake directory.

```sh
sudo nixos-rebuild switch --flake .#web
curl -4 http://localhost:8080/             # Hello from Gate!
curl -4 -I http://localhost:8080/healthz   # 204
curl -4 -I http://localhost:8080/missing   # 404
```

Use `localhost` in the URL so the request matches the configured hostname.
For service status, logs and the generated Rust source, see
[Inspecting Gate](operations.md#inspecting-gate).

## Next steps

Replace `proxy.nix` with the [public HTTPS example](../examples/https.nix)
to proxy a dashboard, or the [OIDC example](../example-proxy.nix) to
require sign-in. Read the [example instructions](README.md#examples) for
the DNS, certificate and client credentials each site needs.
