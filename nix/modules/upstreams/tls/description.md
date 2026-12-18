These options apply to the connection **from Gate to the backend**.
The certificate served to browsers belongs under
[Host TLS](/gate/reference/virtual-hosts/tls/).

<!-- gate:main -->

The address selects the TCP destination, `serverName` identifies the TLS
peer, and `hostHeader` selects the HTTP site. Set `caFile` for a private
trust bundle. Leave `serverName` empty for plain HTTP.
