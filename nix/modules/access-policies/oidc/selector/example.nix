{
  services.gate.accessPolicies.audit.oidc.allow.all = [
    { claim.teams = "auditors"; }
    { claim.sub = "user-42"; }
  ];
}
