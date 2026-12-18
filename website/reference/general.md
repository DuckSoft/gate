Enable Gate once per machine. Each enabled site needs at least one
[listener](/gate/reference/listeners/) and one [virtual host](/gate/reference/virtual-hosts/).

```nix
services.gate = {
  enable = true;
  accessLog = true;
  supplementaryGroups = [ "dashboard" ];
};
```

Add the group only if Gate needs its permissions, for example to connect to
a Unix socket owned by the dashboard service. Check directory traversal
permissions as well as the socket mode. Read the service log with
`journalctl -u gate.service`.
