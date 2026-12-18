Use an existing service such as OAuth2 Proxy to manage browser sign-in.
Gate sends session cookies to the internal check endpoint before forwarding
each protected request.

```nix
services.gate.accessPolicies.external.forwardAuth = {
  checkUrl = "http://127.0.0.1:4180/oauth2/auth";
  loginPath = "/oauth2/start";
};
```

Route the service’s login and callback paths to its own upstream with
`access = "public"` to avoid a login loop. A 2xx response admits the
request. A 401 can start browser login and a 403 denies access. For an API
choose `unauthenticated = "status401";` on the [route](/gate/reference/virtual-hosts/actions/).

With [passIdentity](/gate/reference/access-policies/#passidentity) enabled,
the policy name becomes the issuer and the returned user becomes the subject.
