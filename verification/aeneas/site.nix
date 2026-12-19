# One external policy, a mixed predicate and a login-only policy.
# The site is synthetic. Evaluation never reads the credential path.
{
  services.gate = {
    oidc.providers.company = {
      issuer = "https://issuer.example.test";
      clientId = "company";
      clientSecretFile = "/run/keys/company";
      groupsClaim = "teams";
      claims.department = {
        source = "userInfo";
        type = "string";
      };
    };
    accessPolicies = {
      external.forwardAuth.checkUrl = "http://127.0.0.1:4000/check";
      finance.oidc = {
        provider = "company";
        allow.all = [
          { any = [ "ops" { claim.sub = "owner"; } ]; }
          { claim.department = "finance"; }
        ];
      };
      login.oidc.provider = "company";
    };
  };
}
