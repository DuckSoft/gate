Declare each field used by a [selector](/gate/reference/access-policies/oidc/selector/).
The example below uses an issuer that returns `teams` in UserInfo.
The scope name and the claim name happen to match here. Your provider
may use different names.

Gate checks the requested scopes at build time without contacting the
issuer. At sign-in and renewal, the grant and returned values determine
which tests can pass. A missing field cannot satisfy a membership test.
See [Protect a dashboard](/gate/guides/dashboard/) for the complete flow.

## Example

<!-- gate:main -->
