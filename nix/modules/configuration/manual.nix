{
  title = "Configuration structure";
  description = builtins.readFile ./description.md;
  examples.main = { file = ./example.nix; fixture = "complete"; };
}
