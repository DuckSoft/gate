Select the signing key on each [route](/gate/reference/virtual-hosts/actions/)
that needs an expiring link. Keep the key in a runtime file shared with
the application that generates URLs.

<!-- gate:main -->

The application supplies `md5` and `expires` in the URL query. The
`format` setting controls how Gate reads the secret file. A signed route
still inherits the host’s access policy unless you override `access`.
