# Compile the same expressions as the site renderer, then compare every result
# with a Nix interpreter that works directly on the original expressions.
{ lib }:
let
  legacy = import ./legacy-predicate.nix { inherit lib; };
  groups = import ../nix/claims.nix { inherit lib; };
  rust = import ../nix/rust.nix { inherit lib; };
  resolve = definitions: (lib.evalModules {
    modules = [ { options.allow = groups.option; } ] ++ definitions;
  }).config.allow;
  rejects = expr: !(builtins.tryEval (resolve [ { allow = expr; } ])).success;
  nested = depth: if depth == 1 then "a" else { all = [ (nested (depth - 1)) ]; };
  wide = n: { any = builtins.genList (i: "team-${toString i}") n; };
  invalid = [
    null false 0 "" "line\nbreak" [ "a" ] { } { group = "a"; }
    { any = [ ]; } { all = "a"; } { all = [ "a" ]; any = [ "b" ]; }
    { any = [ "x" { all = [ "y" null ]; } ]; }
    { claim = { }; } { claim = "name"; } { claim.roles = [ "a" ]; }
    { claim.roles = ""; } { claim = { a = "x"; b = "y"; }; }
    { claim.roles = "a"; any = [ "b" ]; }
    (nested 17) (wide 256) { all = [ (wide 127) (wide 127) ]; }
  ];
  leaves = [ "a" "b" ''c"\$'' ];
  # Every ordered binary selector with up to three leaves, including
  # repetitions and both associations. Also keep deeper and wider cases.
  combine = left: right: lib.concatMap (x: lib.concatMap (y: [
    { all = [ x y ]; } { any = [ x y ]; }
  ]) right) left;
  pairs = combine leaves leaves;
  trees = leaves ++ pairs ++ combine leaves pairs ++ combine pairs leaves
    ++ map (pair: { any = [ pair { all = [ "b" "a" ]; } ]; }) pairs
    ++ [ (nested 16) (wide 255) ];
  samples = lib.foldl' (sets: group: sets ++ map (set: set ++ [ group ]) sets)
    [ [ ] ] leaves ++ [ [ "A" "B" ] [ "a" "a" ] [ "team-254" ] ];
  eval = names: expr:
    if builtins.isString expr then builtins.elem expr names
    else if expr ? all then builtins.all (eval names) expr.all
    else builtins.any (eval names) expr.any;
  case = tree:
    let
      compiled = legacy { groupsClaim = "groups"; claims = {}; } (resolve [ { allow = tree; } ]);
      expected = rust.array (map (names: lib.boolToString (eval names tree)) samples);
    in
    "(${compiled}, ${expected})";
  sample = names: "vec![" + lib.concatMapStringsSep ", " (n: rust.string n + ".to_owned()") names + "]";
  typedClient = {
    groupsClaim = "teams";
    claims = {
      "org.\"部门" = { source = "idToken"; type = "string"; };
      outPath = { source = "userInfo"; type = "stringList"; };
    };
  };
  typed = {
    all = [
      { any = [ { claim."org.\"部门" = "finance"; } { claim.sub = "owner"; } ]; }
      { any = [ { claim.outPath = "audit"; } "staff" ]; }
    ];
  };
  # Independent source for the Lean checker. Arrays preserve order and
  # literal field names (including the Nix special case "outPath").
  encode = expr:
    if builtins.isString expr then [ "group" expr ]
    else if expr ? claim then
      let key = builtins.head (builtins.attrNames expr.claim);
      in [ "claim" key expr.claim.${key} ]
    else if expr ? all then [ "all" (map encode expr.all) ]
    else [ "any" (map encode expr.any) ];
  entries = lib.imap0 (i: expr: {
    name = "case-${lib.fixedWidthNumber 3 i}";
    client = 0;
    inherit expr;
  }) trees ++ [
    { name = "external"; client = null; }
    { name = "typed"; client = 1; expr = typed; }
    { name = "zz-login"; client = 1; expr = null; }
  ];
  providers = [
    [ "first" "groups" [ "groups" ] ]
    [ "second" "teams" [ "org.\"部门" "outPath" "teams" ] ]
  ];
  rows = builtins.filter (r: r.client != null) (lib.imap0 (id: r: r // {
    inherit id;
    provider = builtins.elemAt (builtins.elemAt providers r.client) 0;
    group = builtins.elemAt (builtins.elemAt providers r.client) 1;
  }) entries);
  field = { source = "idToken"; type = "string"; requiresScopes = [ ]; };
  plan = claims: groups.plan { inherit claims; groupsClaim = ""; claimsRequest = "auto"; };
  normal = plan { department = field; };
  unusual = { outPath = field; "org.\"team" = field // { source = "userInfo"; }; };
  withDepartment = f: plan (unusual // { department = f; });
  original = withDepartment field;
in
assert normal.hash == builtins.hashString "sha256" (builtins.toJSON normal.fields);
assert builtins.fromJSON original.requestJSON == {
  id_token = { department = null; outPath = null; };
  userinfo."org.\"team" = null;
};
assert original.hash != (plan unusual).hash;
assert original.hash != (withDepartment (field // { type = "stringList"; })).hash;
assert original.hash != (withDepartment (field // { source = "userInfo"; })).hash;
assert original.hash != (withDepartment (field // { requiresScopes = [ "a" ]; })).hash;
assert (withDepartment (field // { requiresScopes = [ "a" "b" ]; })).hash
  == (withDepartment (field // { requiresScopes = [ "b" "a" "b" ]; })).hash;
assert (groups.plan { groupsClaim = "teams"; claims = { }; claimsRequest = "auto"; }).hash
  == (plan { teams = field // { type = "stringList"; }; }).hash;
assert builtins.all rejects invalid;
assert !(builtins.tryEval (resolve [ { allow.any = [ "a" ]; } { allow.any = [ "b" ]; } ])).success;
assert resolve [ { allow = lib.mkDefault "a"; } { allow = "b"; } ] == "b";
assert resolve [ ] == null;
{
  # Use the actual site renderer, including the gap for the external policy.
  config = let
    provider = name: {
      issuer = "https://id.test";
      clientId = name;
      clientSecretFile = "/run/keys/${name}";
    };
    policy = entry: lib.nameValuePair entry.name (
      if entry.client == null then { forwardAuth.checkUrl = "http://127.0.0.1:4000/check"; }
      else { oidc = {
        provider = builtins.head (builtins.elemAt providers entry.client);
      } // lib.optionalAttrs (entry.expr != null) { allow = entry.expr; }; }
    );
  in {
    oidc.providers.first = provider "first" // { groupsClaim = "groups"; };
    oidc.providers.second = provider "second" // typedClient;
    accessPolicies = builtins.listToAttrs (map policy entries);
  };
  source = builtins.toJSON [
    "gate-iap-source" 1 providers (map (r: [ r.name r.client ]) entries)
    (map (r: [ r.id r.name r.provider r.group
      (if r.expr == null then [ "login" ] else [ "require" (encode r.expr) ])
    ]) rows)
  ];
  rust = ''
    #[cfg(compare)]
    fn compare_cases(rows: &[Compiled]) {
        let inputs: &[Vec<String>] = &[${lib.concatMapStringsSep ", " sample samples}];
        let cases: &[(fn(&str, &[Vec<String>]) -> bool, &[bool])] = ${rust.array (map case trees)};
        for (i, (old, expected)) in cases.iter().enumerate() {
            for (names, &want) in inputs.iter().zip(*expected) {
                let slots = std::slice::from_ref(names);
                assert_eq!(old("", slots), want);
                compare(&rows[i], "", slots, want);
            }
        }
        let old: fn(&str, &[Vec<String>]) -> bool = ${legacy typedClient typed};
        let id = cases.len();
        assert!(!allow(id, 0, "", &[]));
        assert!(!allow(id + 2, 0, "", &[]));
        assert!(!allow(id + 3, 1, "", &[]));
        compare(&rows[id + 1], "guest", &[], true);
        compare(&rows[id], "owner", &[], false);
        for mask in 0..16 {
            let subject = if mask & 1 != 0 { "owner" } else { "guest" };
            let mut slots = [vec![], vec![], vec![]];
            for (i, name) in ["finance", "audit", "staff"].iter().enumerate() {
                if mask & (2 << i) != 0 { slots[i].push(name.to_string()); }
            }
            let want = mask & 3 != 0 && mask & 12 != 0;
            assert_eq!(old(subject, &slots), want);
            compare(&rows[id], subject, &slots, want);
        }
    }
  '';
}
