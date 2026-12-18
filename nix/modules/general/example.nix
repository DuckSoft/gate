{
  services.gate = {
    enable = true;
    accessLog = true;
    supplementaryGroups = [ "dashboard" ];
  };
}
