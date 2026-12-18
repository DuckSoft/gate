{
  services.gate.accessPolicies = {
    login.oidc.provider = "company";
    audit.oidc = {
      provider = "company";
      allow.claim.teams = "auditors";
    };
  };
}
