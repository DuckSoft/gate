Each client controls how long a browser can stay signed in.
Here inactivity ends the session after 30 minutes. An active user must
still sign in again after eight hours.

```nix
services.gate.oidc.providers.company.session = {
  idleTimeout = "30m";
  maxAge = "8h";
  refresh = { enable = true; beforeExpiry = "2m"; };
};
```

Ordinary requests use saved [claims](/gate/reference/oidc/providers/claims/).
A request near token expiry can trigger renewal if the provider issued a
refresh token. Successful renewal replaces the saved claims and applies
the policy to that request. Without renewal the ID token can expire first.

Changes at the issuer can take time to reach Gate. An open WebSocket
is checked again when it reconnects. See the
[renewal behavior](https://github.com/peigongdsd/gate/blob/main/docs/operations.md#session-renewal)
for provider errors and expiry.
