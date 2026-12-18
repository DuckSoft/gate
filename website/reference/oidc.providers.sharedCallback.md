By default register one redirect URI per application, for example
`https://app.example.net/_gate/oidc/callback`. Use a shared callback when
several hosts use one client registration and you want one redirect URI.

```nix
services.gate.oidc.providers.company.sharedCallback = {
  host = "login.example.net";
  path = "/oauth2/callback";
};
```

Define `login.example.net` as an [HTTPS host](/gate/reference/virtual-hosts/)
and register `https://login.example.net/oauth2/callback`. Each client
needs a unique host and path pair. Use path segments containing letters,
digits, underscores or hyphens.

Gate returns a single-use ticket to the initiating application. That
origin checks the browser cookie before exchanging the authorization code.
Each application retains its own [session](/gate/reference/oidc/providers/session/).
