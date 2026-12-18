{
  title = "Virtual hosts";
  order = 50;
  description = builtins.readFile ./description.md;
  examples.main = { file = ./example.nix; fixture = "frontend"; };
  children = [
    {
      key = "tls";
      title = "Host TLS";
      description = builtins.readFile ./tls/description.md;
      examples.main = { file = ./tls/example.nix; fixture = "acme"; };
    }
    {
      key = "locations";
      title = "Locations";
      description = builtins.readFile ./locations/description.md;
      examples.main = { file = ./locations/example.nix; fixture = "routes"; };
      source = ../../routes.nix;
    }
    {
      key = "patterns";
      title = "Patterns";
      description = builtins.readFile ./patterns/description.md;
      examples.main = { file = ./patterns/example.nix; fixture = "routes"; };
      source = ../../routes.nix;
    }
    {
      key = "actions";
      title = "Route actions and controls";
      description = builtins.readFile ./actions/description.md;
      examples.main = { file = ./actions/example.nix; fixture = "routes"; };
      source = ../../routes.nix;
      shared = [ "locations" "patterns" ];
    }
    {
      key = "routing";
      title = "Routing";
      description = builtins.readFile ./routing/description.md;
      examples.main = { file = ./routing/example.nix; fixture = "proxySite"; };
    }
  ];
}
