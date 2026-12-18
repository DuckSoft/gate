Use login-only access when everyone who can sign in to this client may use
the application. Omit `oidc.allow` entirely. An explicit `null` is invalid.

<!-- gate:main -->

The `/api` route inherits `login`. It changes how Gate responds to a missing
session while keeping the host’s authorization rule.

| Request without a valid session | Result |
| --- | --- |
| Browser GET to `/` accepting `text/html` | Start sign-in |
| GET to `/api`, even from a browser | 401 Unauthorized |
| WebSocket handshake or POST | 401 Unauthorized |

With a valid session, login-only access requires no group or claim test.
Other route controls, including origin checks, still apply. To restrict
one path to a team, add a [claim-based policy](/gate/reference/access-policies/oidc/claim-based/).
