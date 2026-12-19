A reports service might receive a burst of requests each morning and sit
idle for the rest of the day. Let systemd listen on a Unix socket and start
the application on the first connection. Gate can keep serving other routes
while the application starts.

## Connect Gate to the socket

Start with [your first local site](/gate/guides/first-site/). Import this
module alongside `proxy.nix`. It adds `/reports` to the existing site.
If you already have a socket-activated HTTP service, you only need the
two `services.gate` declarations and your own socket name.

<!-- gate:main -->

`systemdSocket = "reports"` names the NixOS socket entry. Gate resolves
its path at build time and adds `Wants=` and `After=` for `reports.socket`.
Only systemd needs to know which program to run. Here it starts the
matching `reports.service` and passes it the listening socket on file
descriptor 3. The small test server returns its systemd invocation ID.

## Watch the service wake up twice

After switching, check the socket before sending traffic.

```sh
systemctl is-active reports.socket
curl -4 -fsS http://localhost:8080/reports
curl -4 -fsS http://localhost:8080/reports
```

The socket should be active. Two quick requests should print the same ID.
Wait for the application to exit and try again.

```sh
sleep 16
systemctl is-active reports.service
systemctl is-active reports.socket
curl -4 -fsS http://localhost:8080/reports
```

Expect an inactive service, an active socket and a new ID. The 15-second
idle exit belongs to this example application. Gate does not stop services.
For a backend that holds connections open, consider how its idle policy
interacts with the pool's `keepaliveTimeout`.

## Adapt an existing backend

- A socket-activated backend must accept a listening descriptor from
  systemd. If the application creates its own socket, use `unix` instead.
- Keep the socket writable by Gate and its parent directories traversable.
  Gate leaves ownership and group membership under your control.
- Connecting to the socket can succeed immediately while the service is
  still starting. Allow enough `ioTimeout` for the first response headers.
  Increasing `connectTimeout` alone won't help that wait.

See [Upstream endpoints](/gate/reference/upstreams/endpoints/) for the
accepted socket declarations. To observe startup latency, try
[Scrape Gate with Prometheus](/gate/guides/prometheus/).
