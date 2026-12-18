{
  services.gate = {
    signedLinks.downloads.secretFile = "/run/secrets/download-key";
    virtualHosts.localhost.locations."/report" = {
      match = "exact";
      signedLink = "downloads";
      file = { root = "/srv/reports"; relative = "report.pdf"; };
    };
  };
}
