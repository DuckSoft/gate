{
  services.gate.oidc.providers.company = {
    issuer = "https://id.example.net";
    clientId = "dashboard";
    clientSecretFile = "/run/secrets/dashboard-oidc";
  };
}
