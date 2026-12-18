# Shared constructors preserve ordinary NixOS option types and documentation.
{ lib }:
let
  inherit (lib) mkOption types;
  opt =
    type: default: description:
    mkOption { inherit type default description; };
  req = type: description: mkOption { inherit type description; };
  sub = options: types.submodule { inherit options; };
  collection = opts: opt (types.attrsOf (sub opts)) { };
  list = opt (types.listOf types.str) [ ];
  flag = opt types.bool false;
  text = opt types.str "";
  optionalText = opt (types.nullOr types.str) null;
  # Record presence only. Even an explicit null should get the migration hint.
  removedOption = lib.types.mkOptionType {
    name = "removed option";
    emptyValue.value = false;
    merge = _: _: true;
  };
  privatePath = types.addCheck types.str (
    s:
    lib.hasPrefix "/" s
    && !(lib.hasPrefix "/nix/store/" s)
    && !(builtins.hasContext s)
    && builtins.match "[^[:cntrl:]]+" s != null
  );
  ident = s: builtins.match "[a-zA-Z0-9_-]+" s != null;
  rule = assertion: message: {
    inherit assertion;
    message = "services.gate." + message;
  };
  mapRules = attrs: f: lib.concatLists (lib.mapAttrsToList f attrs);
in
{
  inherit opt req sub collection list flag text optionalText privatePath removedOption;
  inherit rule mapRules ident;

  # Keep editorial metadata on the declaration, outside the user's config.
  section = { title, related ? [ ], exampleFile ? null }: option:
    option // {
      gateSection = { inherit title related; }
        // lib.optionalAttrs (exampleFile != null) { example = builtins.readFile exampleFile; };
    };
}
