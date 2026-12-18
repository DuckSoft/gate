---
title: Protect a dashboard
description: Use a team membership returned by your identity provider to restrict access to a dashboard.
---

Suppose the dashboard at `app.example.net` should open only for members of the
**auditors** team. Gate can make that decision before the dashboard sees the
request, even if the application has no sign-in support.

## 1. Check what the issuer returns

Register `https://app.example.net/_gate/oidc/callback` on the dashboard client.
For this example, the issuer grants a scope named `teams` and returns a JSON
array in its UserInfo response.

```json
{ "sub": "user-42", "teams": ["engineering", "auditors"] }
```

The issuer chooses these names. Use a field controlled by an administrator.
The scope authorizes the client to request data. The value `auditors` is what
the policy tests.

## 2. Define the client and policy

Copy the [Claims example](/gate/reference/oidc/providers/claims/#example) into
a module and import it alongside your existing HTTPS site. Replace the issuer,
client ID and secret file path. Keep the secret outside the Nix store.

## 3. Select the policy

Set the host’s default policy in the module that owns the dashboard.

```nix
services.gate.virtualHosts."app.example.net".access = "audit";
```

A location with its own access policy overrides this default.
Review the [access policy fields](/gate/reference/access-policies/) before deploying.

## 4. Verify both outcomes

After rebuilding, open the dashboard in separate browser sessions with an
auditor account and a nonmember account. The auditor reaches the application.
The nonmember should see **403 Forbidden**.

Gate checks the saved claims locally on ordinary requests. A successful
[OIDC renewal](/gate/reference/oidc/providers/session/#refreshenable) replaces
the saved values. Changing a team at the issuer can take time to affect
an existing session.
