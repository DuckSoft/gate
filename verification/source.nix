# The checker starts from named, evaluated options. Never parse site.rs
# to recover the source or copy the generated policy and provider indices.
# Encode attribute names as array elements so even "outPath" is literal.
{ lib, cfg }:
let
  expression = e:
    if builtins.isString e then [ "group" e ]
    else if e ? claim then
      let key = builtins.head (builtins.attrNames e.claim);
      in [ "claim" key e.claim.${key} ]
    else if e ? all then [ "all" (map expression e.all) ]
    else if e ? any then [ "any" (map expression e.any) ]
    else throw "gate: unsupported policy expression";

  client = name: c:
    let
      group = if c.groupsClaim == "" then null else c.groupsClaim;
      fields = c.claims // lib.optionalAttrs (group != null) {
        ${group} = { source = "idToken"; type = "stringList"; requiresScopes = [ ]; };
      };
      field = key: f: [
        key f.source f.type (lib.unique (lib.sort builtins.lessThan f.requiresScopes))
      ];
    in [ name group c.scopes (lib.mapAttrsToList field fields) ];

  binding = name: p: [
    name
    (if p.forwardAuth != null then [ "forward" ] else [
      "oidc" p.oidc.provider
      (if p.oidc.allow == null then [ "login" ] else [ "require" (expression p.oidc.allow) ])
    ])
  ];
in
builtins.toJSON [
  "gate-iap-source" 2
  (lib.mapAttrsToList client cfg.oidc.providers)
  (lib.mapAttrsToList binding cfg.accessPolicies)
]
