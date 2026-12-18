{
  services.gate = {
    defaults.listener.http2IdleTimeout = "2m";
    defaults.upstream.ioTimeout = "30s";
    upstreams.reports.ioTimeout = "5m";
  };
}
