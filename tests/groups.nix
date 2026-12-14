# Compile the same expressions as the site renderer, then compare every result
# with a Nix interpreter that works directly on the original expressions.
{ lib }:
let
  groups = import ../nix/groups.nix { inherit lib; };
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
      compiled = groups.predicate (resolve [ { allow = tree; } ]);
      expected = rust.array (map (names: lib.boolToString (eval names tree)) samples);
    in
    "(${compiled}, ${expected})";
  sample = names: "vec![" + lib.concatMapStringsSep ", " (n: rust.string n + ".to_owned()") names + "]";
in
assert builtins.all rejects invalid;
assert !(builtins.tryEval (resolve [ { allow.any = [ "a" ]; } { allow.any = [ "b" ]; } ])).success;
assert resolve [ { allow = lib.mkDefault "a"; } { allow = "b"; } ] == "b";
assert resolve [ ] == null;
''
  fn main() {
      let inputs: &[Vec<String>] = &[${lib.concatMapStringsSep ", " sample samples}];
      let cases: &[(fn(&[String]) -> bool, &[bool])] = ${rust.array (map case trees)};
      for (i, (allow, expected)) in cases.iter().enumerate() {
          for (names, &want) in inputs.iter().zip(*expected) {
              assert_eq!(allow(names), want, "case {i}, groups {names:?}");
          }
      }
  }
''
