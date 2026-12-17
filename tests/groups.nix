# Compile the same expressions as the site renderer, then compare every result
# with a Nix interpreter that works directly on the original expressions.
{ lib }:
let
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
      compiled = groups.predicate { groupsClaim = "groups"; claims = {}; } (resolve [ { allow = tree; } ]);
      expected = rust.array (map (names: lib.boolToString (eval names tree)) samples);
    in
    "(${compiled}, ${expected})";
  sample = names: "vec![" + lib.concatMapStringsSep ", " (n: rust.string n + ".to_owned()") names + "]";
  typed = groups.predicate {
    groupsClaim = "teams";
    claims = { department = { }; "org.roles" = { }; };
  } {
    all = [
      { any = [ { claim.department = "finance"; } { claim.sub = "owner"; } ]; }
      { any = [ { claim."org.roles" = "audit"; } "staff" ]; }
    ];
  };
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
''
  fn main() {
      let inputs: &[Vec<String>] = &[${lib.concatMapStringsSep ", " sample samples}];
      let cases: &[(fn(&str, &[Vec<String>]) -> bool, &[bool])] = ${rust.array (map case trees)};
      for (i, (allow, expected)) in cases.iter().enumerate() {
          for (names, &want) in inputs.iter().zip(*expected) {
              assert_eq!(allow("", std::slice::from_ref(names)), want, "case {i}, groups {names:?}");
          }
      }
      let check: fn(&str, &[Vec<String>]) -> bool = ${typed};
      for mask in 0..16 {
          let subject = if mask & 1 != 0 { "owner" } else { "guest" };
          let mut slots = [vec![], vec![], vec![]];
          for (i, name) in ["finance", "audit", "staff"].iter().enumerate() {
              if mask & (2 << i) != 0 { slots[i].push(name.to_string()); }
          }
          assert_eq!(check(subject, &slots), mask & 3 != 0 && mask & 12 != 0);
      }
      assert!(!check("owner", &[]));
  }
''
