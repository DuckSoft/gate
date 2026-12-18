Choose this backend when an external service owns sign-in, sessions and the
access decision. It is an alternative to [Native OIDC](/gate/reference/access-policies/oidc/).

For example, an existing OAuth2 Proxy deployment can handle browser sign-in.
Gate sends session cookies to the internal check endpoint before forwarding
each protected request.

<!-- gate:main -->

Route the service’s login and callback paths to its own upstream with
`access = "public"` to avoid a login loop. A 2xx response admits the
request. A 401 can start browser login and a 403 denies access. For an API
choose `unauthenticated = "status401";` on the [route](/gate/reference/virtual-hosts/actions/).

With [passIdentity](/gate/reference/access-policies/#passidentity) enabled,
the policy name becomes the issuer and the returned user becomes the subject.
