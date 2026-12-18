{
  services.gate = {
    oidc.providers.company = {
      issuer = "https://id.example.net";
      clientId = "dashboard";
      clientSecretFile = "/run/secrets/dashboard-oidc";
      scopes = [ "openid" "teams" ];

      claims.teams = {
        source = "userInfo";
        type = "stringList";
        requiresScopes = [ "teams" ];
      };
    };

    accessPolicies.audit.oidc = {
      provider = "company";
      allow.claim.teams = "auditors";
    };
  };
}
