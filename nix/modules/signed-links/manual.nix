{
  title = "Signed links";
  order = 70;
  description = builtins.readFile ./description.md;
  examples.main = { file = ./example.nix; fixture = "basic"; };
}
