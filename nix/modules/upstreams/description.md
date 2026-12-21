A pool groups the backends that serve the same application. Reference
its name with `proxyTo` in a [route](/gate/reference/virtual-hosts/actions/).

<!-- gate:main -->

Gate distributes requests across these endpoints in round-robin order.
The pool inherits the remaining [timeouts](/gate/reference/defaults/).
Set `hostHeader` if the backend expects a specific HTTP host.

## Upstream credentials

Declare backend API keys or bearer tokens under `credentials.<name>.file`
pointing to a runtime path outside the Nix store. Gate mounts only credentials
referenced by at least one route through systemd `LoadCredential`, reads and
validates them once at startup (trimming at most one trailing newline, capped at
4 KiB), and marks credential-backed headers as sensitive. Any route injecting an
upstream credential must use a non-public access policy, and query credentials
also require an explicit `rewrite.query.pass` allow-list.
