Each [pool](/gate/reference/upstreams/) needs at least one endpoint. Use
`address` and `port` for TCP, `unix` for a socket path you supply, or
`systemdSocket` for a socket declared in NixOS. Both Unix forms require
plain HTTP. For HTTPS use TCP and set the [server name](/gate/reference/upstreams/tls/).

This example assumes a local virtual host and a `reports.service` that can
accept a listening socket from systemd.

<!-- gate:main -->

## Socket activation

Try [Start a backend on demand](/gate/guides/socket-activation/) for
a working pair of units and a way to check the service lifecycle.

If the application module already declares `systemd.sockets.reports`, just
reference `"reports"` in the endpoint. Omit the `.socket` suffix. Gate reads
the path at build time from `listenStreams` or `socketConfig.ListenStream`.
Together they must specify a single absolute Unix stream path. Use a literal
path such as `/run/reports.sock`, without systemd specifiers or escapes.

Gate adds `Wants=reports.socket` and `After=reports.socket` to its unit.
The first request to `/reports` connects to that socket. The kernel queues
connections while systemd starts `reports.service` or the unit selected by
`socketConfig.Service`. The backend must support
[socket activation](https://man7.org/linux/man-pages/man5/systemd.socket.5.html).
Gate needs no D-Bus access.

- **Permissions.** The module checks the declared socket owner, group and
  mode for write access. It leaves permissions and group membership alone.
  Use `SocketGroup = "gate"` as above or add an existing dedicated client
  group to [supplementaryGroups](/gate/reference/general/). Make sure Gate
  can also traverse the parent directory from its service sandbox.
- **Cold starts.** A connection can succeed while the application is still
  starting. Allow time for its first response in `ioTimeout`, which applies
  to each ordinary upstream read and write. `connectTimeout` covers connection
  establishment. An unavailable socket follows the usual upstream error path.
- **Idle exit.** To run only on demand, leave the backend service out of
  boot targets and configure its own idle exit. Set the pool's
  `keepaliveTimeout` below that interval if idle connections keep the backend
  awake. Systemd keeps the socket listening for the next request.
