{
  services.gate.virtualHosts.localhost.patterns = [
    {
      regex = "^/old/([0-9]+)$";
      proxyTo = "dashboard";
      rewritePath = "/items/$1";
    }
    { regex = "^/old/"; redirect.target = "/archive"; }
  ];
}
