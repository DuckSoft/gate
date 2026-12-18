{
  services.gate.oidc.providers.company.session = {
    idleTimeout = "30m";
    maxAge = "8h";
    refresh = { enable = true; beforeExpiry = "2m"; };
  };
}
