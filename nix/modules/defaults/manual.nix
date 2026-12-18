{
  title = "Defaults";
  order = 20;
  description = builtins.readFile ./description.md;
  examples.main = { file = ./example.nix; fixture = "reports"; };
}
