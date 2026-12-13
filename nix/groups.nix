# Group expressions are atomic module values. Merging two "any" lists could
# silently grant a second population access to the route.
{ lib }:
let
  rust = import ./rust.nix { inherit lib; };
  maxDepth = 16;
  maxNodes = 256;

  # Carry the remaining node budget across siblings. Check fan-out before
  # descending so even an invalid tree only needs a bounded traversal.
  validate = path: depth: remaining: expr:
    let
      keys = if builtins.isAttrs expr then builtins.attrNames expr else [ ];
      op = builtins.head keys;
      children = expr.${op};
    in
    if depth > maxDepth then
      throw "${path}: group expression exceeds ${toString maxDepth} levels"
    else if remaining < 1 then
      throw "${path}: group expression exceeds ${toString maxNodes} nodes"
    else if builtins.isString expr then
      if builtins.match "[^[:cntrl:]]+" expr != null then remaining - 1
      else throw "${path}: expected a nonempty group identifier without control characters"
    else if keys != [ "all" ] && keys != [ "any" ] then
      throw "${path}: expected a group identifier or exactly one of all and any"
    else if !builtins.isList children || children == [ ] then
      throw "${path}.${op}: expected a nonempty list of group expressions"
    else if builtins.length children >= remaining then
      throw "${path}.${op}: group expression exceeds ${toString maxNodes} nodes"
    else
      lib.foldl' (budget: visit: visit budget) (remaining - 1)
        (lib.imap0 (i: child: budget:
          validate "${path}.${op}[${toString i}]" (depth + 1) budget child
        ) children);

  render = nested: expr:
    if builtins.isString expr then
      "groups.iter().any(|g| g == ${rust.string expr})"
    else
      let
        op = if expr ? all then " && " else " || ";
        children = expr.all or expr.any;
        body = lib.concatMapStringsSep op (render true) children;
      in
      if builtins.length children == 1 then render nested (builtins.head children)
      else if nested then "(${body})" else body;
in
{
  option = lib.mkOption {
    type = lib.types.mkOptionType {
      name = "group expression";
      description = "group identifier or an all/any expression";
      # Omission alone selects login-only access. Explicit null is invalid.
      emptyValue.value = null;
      merge = loc: defs:
        let expr = lib.mergeOneOption loc defs;
        in builtins.seq (validate (lib.showOption loc) 1 maxNodes expr) expr;
    };
    defaultText = lib.literalMD "Any authenticated user of this client";
    description = ''
      Require exact, case-sensitive group membership from the signed ID token.
      Use a string for one group, or nest `all` and `any` with nonempty lists
      (up to 16 levels and 256 nodes). Define the entire expression once.
      Omit this option to require only login.
    '';
    example = { all = [ "employees" { any = [ "operators" "admins" ]; } ]; };
  };

  predicate = expr: if expr == null then "|_| true" else "|groups| ${render false expr}";
}
