{
  title = "Upstreams";
  order = 60;
  description = builtins.readFile ./description.md;
  examples.main = { file = ./example.nix; fixture = "proxy"; };
  children = [
    {
      key = "endpoints";
      title = "Endpoints";
      description = builtins.readFile ./endpoints/description.md;
      examples.main = { file = ./endpoints/example.nix; fixture = "proxy"; };
    }
    {
      key = "tls";
      title = "Upstream TLS";
      description = builtins.readFile ./tls/description.md;
      examples.main = { file = ./tls/example.nix; fixture = "proxy"; };
    }
  ];
}
