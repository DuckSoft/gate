---
title: Listener lifecycle
description: Startup ordering, IPv6 dual-stack sockets, SO_BINDTODEVICE supervision, /proc readiness checks, and graceful shutdown.
---

Gate's listener lifecycle is coordinated by `src/ingress.rs`, `src/device.rs`,
and `src/ready.rs` so that systemd readiness (`READY=1`) reflects actual kernel
socket state and overlay interfaces recover automatically without restarting
the daemon.

## Unscoped listeners (`Scope::Any`)

For unscoped IP listeners:

1. **UDP before TCP for HTTP/3:** if `http3 = true`, `Ingress::start_service`
   binds all UDP QUIC sockets *before* starting the Pingora TCP
   `listening::Service`. That way, once the TCP socket is observable in
   `/proc/self/net/tcp{,6}`, HTTP/3 is guaranteed to be bound as well.
2. **Dual-stack isolation:** IPv6 sockets explicitly set `IPV6_V6ONLY = true`
   (`opt.ipv6_only = Some(true)` in `src/ingress.rs`, `sock.set_only_v6(true)`
   in `src/device.rs`), allowing `0.0.0.0` and `::` to share the same port
   without conflict.
3. **Plain HTTP pre-TLS hook:** when `redirectPlainHTTP = true`, Pingora's
   `set_pre_tls_callback` installs `plain::Redirect` before the TLS acceptor.
4. **Pingora FD table:** `Ingress::listen_addresses` registers only `Scope::Any`
   TCP addresses with Pingora's process-wide listener table.

## Device-bound listeners (`Scope::Devices`, `src/device.rs`)

Device-bound listeners cannot use Pingora's global address-keyed FD table
because multiple interfaces may bind the same wildcard address (`0.0.0.0:443`).
Instead, Gate spawns one `device::supervise` task per `(listener, device)`:

1. **Interface polling (no netlink):** Gate checks `rustix::net::netdevice::name_to_index`
   (`if_nametoindex` on an unbound `UnixDatagram` socket) every **1 second**
   (`INTERVAL`). If the interface does not exist (`ENODEV`), the task records
   `State::Waiting` in `device::STATES` and retries.
2. **Socket creation and `SO_BINDTODEVICE`:** Once an `ifindex` is found, Gate
   creates TCP (`SO_REUSEADDR`, `IPV6_V6ONLY`, `listen(1024)`) and, if
   `http3 = true`, UDP QUIC sockets, binding each with
   `sock.bind_device(Some(name.as_bytes()))`.
3. **Post-bind race verification:** Immediately after binding, Gate re-calls
   `name_to_index` and verifies the `ifindex` is unchanged. If the interface
   was recreated mid-bind, Gate drops the sockets and retries.
4. **Private Pingora `Fds` table:** Gate passes the bound TCP FDs into a
   per-device Pingora `listening::Service` via a private `Fds` instance and
   records `State::Active(ifindex)`.
5. **Recreation recovery:** While active, the supervisor continues polling
   `name_to_index` every 1 second. If the `ifindex` changes (or disappears),
   Gate drops the QUIC endpoints, signals the local `watch` channel
   (`stop.send(true)`) to stop the per-device TCP service, awaits its exit, and
   loops back to rebind.

## Systemd readiness (`src/ready.rs`)

`ready::notify()` spawns a short-lived thread that polls every **100 ms** up to
a **25-second** deadline (inside systemd's `TimeoutStartSec = 35`):

- **Unscoped TCP listeners:** scans `/proc/self/fd` for socket inodes owned by
  the Gate process and cross-references `/proc/self/net/tcp` and
  `/proc/self/net/tcp6` for entries in state `0A` (`TCP_LISTEN`) matching every
  expected bind address.
- **Device-bound listeners:** checks `device::ready()`:
  - Every configured `(listener, device)` must have recorded an initial state
    in `device::STATES`.
  - Any device whose transport sets `requiredForReadiness = true` must be in
    `State::Active(_)`.
- When all checks pass, Gate sends `READY=1` to `$NOTIFY_SOCKET` (supporting
  both abstract `@...` and filesystem Unix datagram sockets).
- If the 25-second deadline expires, Gate logs an error and calls
  `std::process::exit(1)`.

## Failure propagation and graceful shutdown

- **Fail-fast on listener exit:** in `Ingress::start_service`, if any listener
  or supervisor task exits or panics while `*shutdown.borrow()` is still
  `false`, Gate logs an error and immediately exits with code `1` so systemd
  detects partial listener failure and restarts the service.
- **Graceful shutdown:** `ServerConf` configures `grace_period_seconds = 5` and
  `graceful_shutdown_timeout_seconds = 30`. Pingora's `ShutdownWatch` is
  propagated to all TCP services, QUIC endpoints, and device supervisors.
- **No Pingora binary upgrade (`-u`):** `Server::new_with_opt_and_conf(None,
  conf)` does not expose Pingora CLI upgrade flags; configuration changes
  restart `gate.service` via NixOS activation.

## See also

- [Transports and network boundaries](/gate/concepts/transports/)
- [Concurrency model](/gate/internals/concurrency/)
- [Deployment and upgrades](/gate/operations/deployment/)
