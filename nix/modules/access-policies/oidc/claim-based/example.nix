{
  services.gate = {
    accessPolicies = {
      login.oidc.provider = "company";
      audit.oidc = {
        provider = "company";
        allow.claim.teams = "auditors";
      };
    };

    virtualHosts."app.example.net" = {
      access = "login";
      locations."/reports" = {
        access = "audit";
        proxyTo = "dashboard";
      };
    };
  };
}
