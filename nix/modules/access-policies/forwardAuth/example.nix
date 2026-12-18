{
  services.gate.accessPolicies.external.forwardAuth = {
    checkUrl = "http://127.0.0.1:4180/oauth2/auth";
    loginPath = "/oauth2/start";
  };
}
