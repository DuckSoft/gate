# Frozen comparison oracle from e2214a3. No production import.
{ lib }:
let
  rust = import ../nix/rust.nix { inherit lib; };
  schema = p: p.claims // lib.optionalAttrs (p.groupsClaim != "") { ${p.groupsClaim} = {}; };
  claimName = expr: builtins.head (builtins.attrNames expr.claim);
  fold = leaf: branch: path: expr:
    if builtins.isString expr then leaf path null expr
    else if expr ? claim then leaf path (claimName expr) expr.claim.${claimName expr}
    else
      let op = if expr ? all then "all" else "any";
      in branch path op (lib.imap0 (i: fold leaf branch "${path}.${op}[${toString i}]") expr.${op});

  render = p:
    let
      slots = builtins.listToAttrs (lib.imap0 (i: name: lib.nameValuePair name (toString i))
        (builtins.attrNames (schema p)));
      leaf = _: key: value: _:
        let
          name = if key == null then p.groupsClaim else key;
          slot = slots.${name};
          lookup = if slot == "0" then "_claims.first()" else "_claims.get(${slot})";
        in if name == "sub" then "_subject == ${rust.string value}"
        else "${lookup}.is_some_and(|xs| xs.iter().any(|x| x == ${rust.string value}))";
      branch = _: op: children: nested:
        if builtins.length children == 1 then (builtins.head children) nested
        else
          let body = lib.concatMapStringsSep (if op == "all" then " && " else " || ") (child: child true) children;
          in if nested then "(${body})" else body;
    in expr: fold leaf branch "" expr false;
in p: expr: if expr == null then "|_, _| true" else "|_subject, _claims| ${render p expr}"
