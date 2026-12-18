{
  services.gate = {
    accessPolicies.login.oidc.provider = "company";
    virtualHosts."app.example.net" = {
      access = "login";
      locations."/healthz" = {
        match = "exact";
        access = "public";
        returnStatus = 204;
      };
    };
  };
}
