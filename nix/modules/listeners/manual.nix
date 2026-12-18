{
  title = "Listeners";
  order = 30;
  description = builtins.readFile ./description.md;
  examples.main = { file = ./example.nix; fixture = "host"; };
}
