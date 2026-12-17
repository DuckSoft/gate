# Claim expressions are atomic module values. Merging two "any" lists could
# silently grant a second population access to the route.
{ lib }:
let
  rust = import ./rust.nix { inherit lib; };
  maxDepth = 16;
  maxNodes = 256;

  literal = value: builtins.isString value && builtins.match "[^[:cntrl:]]+" value != null;
  singleClaim = value: builtins.isAttrs value && builtins.length (builtins.attrNames value) == 1;
  claimName = expr: builtins.head (builtins.attrNames expr.claim);
  schema = p: p.claims // lib.optionalAttrs (p.groupsClaim != "") {
    ${p.groupsClaim} = { source = "idToken"; type = "stringList"; requiresScopes = [ ]; };
  };
  # builtins.toJSON coerces any attrset with an outPath attribute to that
  # value. Encode literal claim names individually, in the same order as slots.
  object = encode: attrs:
    "{" + lib.concatStringsSep "," (lib.mapAttrsToList
      (key: value: "${builtins.toJSON key}:${encode value}") attrs) + "}";
  plan = p:
    let
      fields = lib.mapAttrs (_: field: {
        inherit (field) source type;
        requiresScopes = lib.unique (lib.sort builtins.lessThan field.requiresScopes);
      }) (schema p);
      bySource = source: lib.filterAttrs (_: c: c.source == source) fields;
      request = lib.filterAttrs (_: values: values != { }) {
        id_token = bySource "idToken";
        userinfo = bySource "userInfo";
      };
    in {
      inherit fields;
      hash = builtins.hashString "sha256" (object builtins.toJSON fields);
      requestJSON = if request == { } || p.claimsRequest == "never" then null
        else object (object (_: "null")) request;
    };

  # Carry the remaining node budget across siblings. Check fan-out before
  # descending so even an invalid tree only needs a bounded traversal.
  validate = path: depth: remaining: expr:
    let
      keys = if builtins.isAttrs expr then builtins.attrNames expr else [ ];
      op = builtins.head keys;
      children = expr.${op};
    in
    if depth > maxDepth then
      throw "${path}: claim expression exceeds ${toString maxDepth} levels"
    else if remaining < 1 then
      throw "${path}: claim expression exceeds ${toString maxNodes} nodes"
    else if builtins.isString expr then
      if literal expr then remaining - 1
      else throw "${path}: expected a nonempty group identifier without control characters"
    else if keys == [ "claim" ] then
      if singleClaim children && literal (claimName expr) && literal children.${claimName expr}
      then remaining - 1
      else throw "${path}.claim: expected one nonempty claim name and string value"
    else if keys != [ "all" ] && keys != [ "any" ] then
      throw "${path}: expected a group identifier or exactly one of claim, all and any"
    else if !builtins.isList children || children == [ ] then
      throw "${path}.${op}: expected a nonempty list of claim expressions"
    else if builtins.length children >= remaining then
      throw "${path}.${op}: claim expression exceeds ${toString maxNodes} nodes"
    else
      lib.foldl' (budget: visit: visit budget) (remaining - 1)
        (lib.imap0 (i: child: budget:
          validate "${path}.${op}[${toString i}]" (depth + 1) budget child
        ) children);

  # Walk the same validated expression for reference checking and code generation.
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
in
{
  inherit plan schema literal;
  references = rule: path: p: expr:
    let
      fields = schema p;
      leaf = loc: key: _: [
        (if key == null then rule (p.groupsClaim != "") "${loc} requires groupsClaim on the selected provider"
         else rule (key == "sub" || builtins.hasAttr key fields)
           "${loc}.claim references undeclared claim ${key} on the selected provider")
      ];
    in if expr == null then [ ] else fold leaf (_: _: lib.concatLists) path expr;

  option = lib.mkOption {
    type = lib.types.mkOptionType {
      name = "claim expression";
      description = "claim, group identifier or an all/any expression";
      # Omission alone selects login-only access. Explicit null is invalid.
      emptyValue.value = null;
      merge = loc: defs:
        let expr = lib.mergeOneOption loc defs;
        in builtins.seq (validate (lib.showOption loc) 1 maxNodes expr) expr;
    };
    defaultText = lib.literalMD "Any authenticated user of this client";
    description = ''
      Use `claim.<name> = "value"` for case-sensitive string equality or string list membership.
      The verified subject `sub` is always available. Bare strings require `groupsClaim`.
      Nest `all` and `any` with nonempty lists
      (up to 16 levels and 256 nodes). Define the entire expression once.
      Omit this option to require only login.
    '';
    example = { all = [ "employees" { any = [ "operators" "admins" ]; } ]; };
  };

  predicate = p: expr: if expr == null then "|_, _| true" else "|_subject, _claims| ${render p expr}";
}
