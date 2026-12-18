{
  title = "OIDC providers";
  order = 80;
  description = builtins.readFile ./description.md;
  examples.main = { file = ./example.nix; fixture = "loginSite"; };
  children = [
    {
      key = "claims";
      title = "Claims";
      description = builtins.readFile ./claims/description.md;
      examples.main = { file = ../../../examples/claims.nix; fixture = "audit"; };
      related = [ "oidc.providers" "accessPolicies" ];
    }
    {
      key = "session";
      title = "Sessions";
      description = builtins.readFile ./session/description.md;
      examples.main = { file = ./session/example.nix; fixture = "client"; };
    }
    {
      key = "sharedCallback";
      title = "Shared callback";
      description = builtins.readFile ./sharedCallback/description.md;
      examples.main = { file = ./sharedCallback/example.nix; fixture = "callback"; };
    }
  ];
}
