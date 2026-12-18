{
  title = "General settings";
  order = 10;
  description = builtins.readFile ./description.md;
  examples.main = { file = ./example.nix; fixture = "basic"; };
}
