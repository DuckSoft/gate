# services.gate.accessPolicies selects one authentication backend per named rule.
{ lib, cfg, gateLib, claimsPolicy, }:
let
  inherit (lib) types mkOption;
  inherit (gateLib) collection opt req sub optionalText flag removedOption rule mapRules;
in
{
  options.accessPolicies =
    gateLib.section (import ./manual.nix) (collection
      {
        provider = mkOption { type = removedOption; visible = false; description = "Removed. Use oidc.provider."; };
        requireAnyGroup = mkOption { type = removedOption; visible = false; description = "Removed. Use oidc.allow.any."; };
        oidc = opt (types.nullOr (sub {
          provider = req types.nonEmptyStr "Name of the client configured in `oidc.providers`.";
          allow = claimsPolicy.option;
        })) null "Authenticate with Gate's native OpenID Connect client. Choose exactly one of oidc and forwardAuth.";
        forwardAuth =
          opt
            (types.nullOr (sub {
              checkUrl = req types.nonEmptyStr "Absolute URL of the authentication check endpoint, including its path.";
              unixSocket = optionalText "Optional Unix socket for reaching the authentication service instead of TCP.";
              loginPath =
                opt types.str "/oauth2/start"
                  "Local sign-in path for eligible requests when the external check returns 401.";
            }))
            null
            "Delegate authentication to an external HTTP service. A successful 2xx check admits the request.";
        passIdentity = flag "Send two Gate-specific HTTP headers to the upstream. With native OIDC, `X-Gate-Issuer` and `X-Gate-Subject` carry the issuer URL and verified subject. With `forwardAuth` they carry the policy name and the user returned in `X-Auth-Request-User`.";
      }
      "Named rules referenced by host or route access. The name `public` is reserved for anonymous access.");

  checks = mapRules cfg.accessPolicies (
    name: p:
    let
      path = lib.showOption [ "accessPolicies" name ];
      client = if p.oidc == null then null else cfg.oidc.providers.${p.oidc.provider} or null;
    in
    [
      (rule (!p.provider) "${path}.provider was removed. Use ${path}.oidc.provider instead.")
      (rule (!p.requireAnyGroup)
        "${path}.requireAnyGroup was removed. Use ${path}.oidc.allow.any or omit allow for an empty list.")
      (rule (name != "public") "${path} is reserved for anonymous access")
      (rule ((p.oidc != null) != (p.forwardAuth != null))
        "${path} requires exactly one of oidc and forwardAuth")
      (rule (p.oidc == null || client != null) "${path}.oidc.provider references an unknown client")
      (rule (p.forwardAuth == null || (
        lib.hasPrefix "/" p.forwardAuth.loginPath && !lib.hasPrefix "//" p.forwardAuth.loginPath
      )) "${path}.forwardAuth.loginPath requires a local path")
    ] ++ lib.optionals (client != null) (claimsPolicy.references rule "${path}.oidc.allow" client p.oidc.allow)
  );
}
