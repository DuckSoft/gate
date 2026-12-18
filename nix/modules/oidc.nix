# services.gate.oidc.providers defines each client and its session and claim schema.
{ lib, cfg, gateLib, claimsPolicy, timeouts, }:
let
  inherit (lib) types;
  inherit (gateLib) ident collection req opt privatePath list text sub rule mapRules;
  duration = opt timeouts.duration;
in
{
  options.oidc.providers = gateLib.section { title = "OIDC providers"; } (collection {
    issuer = req types.str "HTTPS issuer URL used for discovery and ID token validation.";
    clientId = req types.str "Client identifier registered with the identity provider.";
    clientSecretFile = req privatePath "Absolute path outside the Nix store to the client secret. systemd loads the file as a service credential.";
    scopes = opt (types.listOf types.str) [
      "openid"
    ] "OAuth scope tokens requested at login. Include `openid`. Gate never infers scopes from claim names.";
    session = {
      maxAge = duration "7d"
        "Maximum session age since login. Refresh never extends this deadline. Use a positive duration such as 30m, 8h or 7d. Without refresh the ID token can expire sooner.";
      idleTimeout = duration "24h"
        "Expire a session after this much time without an authenticated request. WebSocket frames do not count as requests. Use a positive duration in s, m, h or d.";
      refresh = {
        enable = opt types.bool true
          "Refresh identity on demand when the provider issues a refresh token. Gate stores the token encrypted and requires a fresh signed ID token to renew access.";
        beforeExpiry = duration "2m"
          "Start refreshing on the first request within this interval of ID token expiry. Gate limits the interval to half the token lifetime. Use a positive duration in s, m, h or d.";
      };
    };
    groupsClaim = text "Name of the ID token string array used by bare group selectors. An empty string disables this shorthand. Do not declare the same key in `claims`.";
    claimsRequest = opt (types.enum [ "auto" "always" "never" ]) "auto"
      "Request declared fields via the voluntary OIDC claims parameter when advertised by discovery (auto), always or never. This controls the sign-in request only. Gate still reads eligible fields from their configured sources.";
    claims = gateLib.section {
      title = "Claims";
      related = [ "oidc.providers" "accessPolicies" ];
      exampleFile = ../../examples/claims.nix;
    } (collection {
      source = req (types.enum [ "idToken" "userInfo" ])
        "Read this field exclusively from the verified ID token or from UserInfo at login and renewal. Selecting UserInfo requires a discovered HTTPS endpoint returning JSON with the same subject.";
      type = req (types.enum [ "string" "stringList" ])
        "Require a JSON string for equality or an array of strings for membership. A missing or malformed field satisfies no test on that field.";
      requiresScopes = list "Nix checks that the client requests each listed scope. Gate also checks the original grant and current token response. An empty list adds no scope requirement.";
    } "Authorization fields keyed by literal top-level JSON names. The verified subject `sub` is built in. Declare only trusted values. Gate stores all eligible declared fields for this client, including fields unused by the current policy.");
    signingAlgorithm = opt (types.enum [
      "RS256"
      "ES256"
    ]) "RS256" "Accepted signing algorithm for ID tokens from this provider.";
    sharedCallback =
      opt
        (types.nullOr (sub {
          host = req types.str "Configured HTTPS virtual host that receives the shared callback.";
          path = req types.str "Unique callback path on that host, outside the reserved `/_gate/` prefix.";
        }))
        null
        "Register one callback for several hosts. By default each host receives its own callback at `/_gate/oidc/callback`.";
  } "Named OpenID Connect clients. A protected host uses one provider across its native policies.");

  checks = mapRules cfg.oidc.providers (
    n: p: [
      (rule (
        ident n && lib.hasPrefix "https://" p.issuer && builtins.elem "openid" p.scopes
      ) "oidc.providers.${n} requires HTTPS issuer and openid scope")
      (rule (
        p.sharedCallback == null
        || (
          lib.hasPrefix "https://" (cfg.virtualHosts.${p.sharedCallback.host}.publicOrigin or "")
          && builtins.match "(/[a-zA-Z0-9_-]+)+" p.sharedCallback.path != null
          && !(lib.hasPrefix "/_gate/" (p.sharedCallback.path + "/"))
          && builtins.all (
            other: other == n || cfg.oidc.providers.${other}.sharedCallback != p.sharedCallback
          ) (builtins.attrNames cfg.oidc.providers)
        )
      ) "oidc.providers.${n}.sharedCallback requires a unique path on a configured HTTPS virtual host")
      (rule (builtins.all (s: builtins.match "[!-~]+" s != null && !(lib.hasInfix "\"" s || lib.hasInfix "\\" s)) p.scopes)
        "oidc.providers.${n}.scopes must contain individual OAuth scope tokens")
      (rule (p.groupsClaim == "" || !(builtins.hasAttr p.groupsClaim p.claims))
        "oidc.providers.${n}.groupsClaim conflicts with an explicit claim")
    ] ++ mapRules (claimsPolicy.schema p) (name: field:
      let path = lib.showOption [ "oidc" "providers" n "claims" name ];
      in [
        (rule (claimsPolicy.literal name && name != "sub") "${path} requires a valid name other than reserved sub")
        (rule (builtins.all (scope: builtins.elem scope p.scopes) field.requiresScopes)
          "${path}.requiresScopes missing from scopes: ${lib.concatStringsSep ", " (lib.subtractLists p.scopes field.requiresScopes)}")
      ])
  );
}
