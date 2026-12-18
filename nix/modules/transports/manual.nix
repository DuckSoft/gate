{
  title = "Transports";
  order = 40;
  description = builtins.readFile ./description.md;
  examples.main = { file = ./example.nix; fixture = "device"; };
  examples.nebula = { file = ./nebula.nix; fixture = "nebula"; };
}
