{
  title = "Access policies";
  order = 90;
  description = builtins.readFile ./description.md;
  examples.main = { file = ./example.nix; fixture = "policy"; };
  children = [
    {
      key = "oidc";
      title = "Native OIDC";
      description = builtins.readFile ./oidc/description.md;
      examples.main = { file = ./oidc/example.nix; fixture = "claims"; };
    }
    {
      key = "oidc.selector";
      title = "Selector grammar";
      description = builtins.readFile ./oidc/selector/description.md;
      examples.main = { file = ./oidc/selector/example.nix; fixture = "selector"; };
      about = "oidc.allow";
      source = ../../claims.nix;
    }
    {
      key = "forwardAuth";
      title = "Forward authentication";
      description = builtins.readFile ./forwardAuth/description.md;
      examples.main = { file = ./forwardAuth/example.nix; fixture = "external"; };
    }
  ];
}
