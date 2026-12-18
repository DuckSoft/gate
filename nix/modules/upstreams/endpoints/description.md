Supply a nonempty list. Each entry describes one TCP destination or one
Unix socket. Keep the scheme on the [pool](/gate/reference/upstreams/).

<!-- gate:main -->

A Unix socket requires plain HTTP and an absolute path. Give Gate permission
to reach the socket through [supplementary groups](/gate/reference/general/).
For HTTPS use TCP and set the [server name](/gate/reference/upstreams/tls/).
