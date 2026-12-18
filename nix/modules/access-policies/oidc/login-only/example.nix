{
  services.gate = {
    accessPolicies.login.oidc.provider = "company";
    virtualHosts."app.example.net" = {
      access = "login";
      locations."/api" = {
        proxyTo = "dashboard";
        unauthenticated = "status401";
      };
    };
  };
}
