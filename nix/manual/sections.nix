{ lib, system }:
let
  prefix = [ "services" "gate" ];
  fixtures = import ./fixtures.nix;
  relative = path: lib.removePrefix (toString ../.. + "/") (toString path);
  # The same file supplies the displayed source and the module under test.
  example = { file, fixture }:
    let
      site = system.extendModules {
        modules = [ file ] ++ fixtures.${fixture} ++ lib.optional (fixture != "complete")
          { services.gate.enable = lib.mkDefault true; };
      };
    in
    builtins.addErrorContext "while checking Gate manual example ${relative file}" (
      if site.config.services.gate.enable then
        builtins.seq site.config.system.build.gateSource.drvPath (builtins.readFile file)
      else
        throw "The example site must enable services.gate"
    );
  article = meta: {
    inherit (meta) title description;
    examples = lib.mapAttrs (_: example) (meta.examples or { });
  };
  guide = meta:
    article meta // {
      inherit (meta) slug;
      summary = meta.summary or "";
    };
  section = key: source: meta:
    article meta // {
      inherit key;
      source = relative (meta.source or source);
      related = meta.related or [ ];
      order = meta.order or 100;
      shared = meta.shared or [ ];
      about = meta.about or null;
    };
  # Only the root of a component needs an annotation. Ordinary descendants
  # inherit the nearest page, including through attrsOf and listOf.
  component = o:
    let
      meta = o.gateSection;
      key = lib.concatStringsSep "." (lib.drop (builtins.length prefix) o.loc);
      source = builtins.head o.declarations;
      child = i: c:
        (section (key + "." + c.key) source c) // {
          order = i;
          shared = map (s: key + "." + s) (c.shared or [ ]);
          about = if c ? about then key + "." + c.about else null;
        };
    in
    [ (section key source meta) ] ++ lib.imap0 child (meta.children or [ ]);
in
{
  introduction = article (import ../modules/configuration/manual.nix);
  guides = map guide (import ./guides.nix);
  inherit prefix;
  sections = [
    ((section "general" ../module.nix (import ../modules/general/manual.nix)) // { root = true; })
    (section "defaults" ../timeouts.nix (import ../modules/defaults/manual.nix))
  ] ++ lib.concatMap component (
    lib.filter (o: o ? gateSection) (lib.collect lib.isOption system.options.services.gate)
  );
}
