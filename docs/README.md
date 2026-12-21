# Configuring Gate

A NixOS module can declare an app's backend and routes alongside the app.
Another module can own the HTTPS listener and the sign-in policy. Nix merges
them under `services.gate` and compiles one proxy for the host.

[Getting started](getting-started.md) · [Try an example](#examples) · [Look up an option](options.md) · [Operate a running proxy](operations.md)

## How a request reaches an app

Suppose a browser requests `https://app.example.net/admin`. The listener
determines which hosts can answer. The host selects a route, and the route
inherits the host's access policy unless it names its own.

```mermaid
flowchart TD
    T["Transport · IP or a device"] --> L["Listener · HTTPS on 443"]
    L --> H["Virtual host · app.example.net"]
    H --> R["Route · /admin"]
    R --> P{"Effective access policy"}
    P -->|public| A["Route action"]
    P -->|oidc| O["Check session and claim rule"]
    P -->|forwardAuth| F["Ask the auth service"]
    O -->|allowed| A
    F -->|allowed| A
    A -->|proxyTo| U["Upstream · dashboard"]
    A --> B["File, redirect or status"]
```

Gate tries exact locations first, then patterns in list order, then the
longest matching segment prefix. If `/admin` requires a group and a signed-in
user lacks it, Gate returns 403. It never retries the less restrictive `/`
route. See [Gate as an identity-aware proxy](iap.md) for how sign-in,
claim checks and session renewal fit together.

## Module outline

Names such as `dashboard` and `company` are yours to choose. For example,
`proxyTo = "dashboard";` refers to `services.gate.upstreams.dashboard`.
Follow a field to see its type, default and description.

| Under `services.gate` | What you decide | Frequently used options |
| --- | --- | --- |
| Service | Whether Gate runs and what it logs | [`enable`](options.md#servicesgateenable) · [`accessLog`](options.md#servicesgateaccesslog) · [`supplementaryGroups`](options.md#servicesgatesupplementarygroups) |
| [`defaults`](operations.md#connection-timeouts) | How long idle connections and backend I/O can wait | [`listener.http2IdleTimeout`](options.md#servicesgatedefaultslistenerhttp2idletimeout) · [`upstream.ioTimeout`](options.md#servicesgatedefaultsupstreamiotimeout) |
| [`transports`](options.md#servicesgatetransports) | Which network or interfaces to bind | [`type`](options.md#servicesgatetransportsnametype) · [`network`](options.md#servicesgatetransportsnamenetwork) · [`interfaces`](options.md#servicesgatetransportsnameinterfaces) · [`requiredForReadiness`](options.md#servicesgatetransportsnamerequiredforreadiness) |
| [`listeners`](options.md#servicesgatelisteners) | Where to accept connections | [`transport`](options.md#servicesgatelistenersnametransport) · [`addresses`](options.md#servicesgatelistenersnameaddresses) · [`protocol`](options.md#servicesgatelistenersnameprotocol) · [`port`](options.md#servicesgatelistenersnameport) · [`openFirewall`](options.md#servicesgatelistenersnameopenfirewall) |
| [`virtualHosts`](options.md#servicesgatevirtualhosts) | Which hostnames a listener serves | [`listeners`](options.md#servicesgatevirtualhostsnamelisteners) · [`publicOrigin`](options.md#servicesgatevirtualhostsnamepublicorigin) · [`tls.useACMEHost`](options.md#servicesgatevirtualhostsnametlsuseacmehost) · [`access`](options.md#servicesgatevirtualhostsnameaccess) |
| [`virtualHosts.<name>.locations`](options.md#servicesgatevirtualhostsnamelocations) | Which literal path matches | [`metrics`](options.md#servicesgatevirtualhostsnamelocationsnamemetrics) · [`match`](options.md#servicesgatevirtualhostsnamelocationsnamematch) · [`proxyTo`](options.md#servicesgatevirtualhostsnamelocationsnameproxyto) · [`access`](options.md#servicesgatevirtualhostsnamelocationsnameaccess) |
| [`virtualHosts.<name>.patterns`](options.md#servicesgatevirtualhostsnamepatterns) | Which regex matches, in list order | [`regex`](options.md#servicesgatevirtualhostsnamepatternsregex) · [`rewritePath`](options.md#servicesgatevirtualhostsnamepatternsrewritepath) |
| [`accessPolicies`](options.md#servicesgateaccesspolicies) | Who may use a host or route | [`oidc.provider`](options.md#servicesgateaccesspoliciesnameoidcprovider) · [`oidc.allow`](options.md#servicesgateaccesspoliciesnameoidcallow) · [`forwardAuth`](options.md#servicesgateaccesspoliciesnameforwardauth) · [`passIdentity`](options.md#servicesgateaccesspoliciesnamepassidentity) |
| [`oidc.providers`](options.md#servicesgateoidcproviders) | Which client signs users in, which claims it supplies and when sessions expire | [`issuer`](options.md#servicesgateoidcprovidersnameissuer) · [`clientId`](options.md#servicesgateoidcprovidersnameclientid) · [`scopes`](options.md#servicesgateoidcprovidersnamescopes) · [`claims`](options.md#servicesgateoidcprovidersnameclaims) · [`groupsClaim`](options.md#servicesgateoidcprovidersnamegroupsclaim) · [`session.maxAge`](options.md#servicesgateoidcprovidersnamesessionmaxage) |
| [`upstreams`](options.md#servicesgateupstreams) | Where to send proxied requests | [`endpoints`](options.md#servicesgateupstreamsnameendpoints) · [`protocol`](options.md#servicesgateupstreamsnameprotocol) · [`tls.serverName`](options.md#servicesgateupstreamsnametlsservername) |
| [`signedLinks`](options.md#servicesgatesignedlinks) | Which key verifies an expiring download link | [`secretFile`](options.md#servicesgatesignedlinksnamesecretfile) · [`format`](options.md#servicesgatesignedlinksnameformat) |

<details>
<summary>Browse every option by section</summary>

Each path below is relative to `services.gate`. Replace `<name>` with the
attribute key. An asterisk denotes a list element.

**Top level**

[`enable`](options.md#servicesgateenable) ·
[`accessLog`](options.md#servicesgateaccesslog) ·
[`accessPolicies`](options.md#servicesgateaccesspolicies) ·
[`listeners`](options.md#servicesgatelisteners) ·
[`oidc.providers`](options.md#servicesgateoidcproviders) ·
[`signedLinks`](options.md#servicesgatesignedlinks) ·
[`supplementaryGroups`](options.md#servicesgatesupplementarygroups) ·
[`transports`](options.md#servicesgatetransports) ·
[`upstreams`](options.md#servicesgateupstreams) ·
[`virtualHosts`](options.md#servicesgatevirtualhosts)

**`defaults.listener`**

[`http1IdleTimeout`](options.md#servicesgatedefaultslistenerhttp1idletimeout) ·
[`http2IdleTimeout`](options.md#servicesgatedefaultslistenerhttp2idletimeout)

**`defaults.metrics`**

[`granularity.latency`](options.md#servicesgatedefaultsmetricsgranularitylatency) ·
[`granularity.requests`](options.md#servicesgatedefaultsmetricsgranularityrequests) ·
[`include`](options.md#servicesgatedefaultsmetricsinclude) ·
[`virtualHosts`](options.md#servicesgatedefaultsmetricsvirtualhosts)

**`defaults.upstream`**

[`connectTimeout`](options.md#servicesgatedefaultsupstreamconnecttimeout) ·
[`ioTimeout`](options.md#servicesgatedefaultsupstreamiotimeout) ·
[`keepaliveTimeout`](options.md#servicesgatedefaultsupstreamkeepalivetimeout) ·
[`websocketIoTimeout`](options.md#servicesgatedefaultsupstreamwebsocketiotimeout)

**`transports.<name>`**

[`addresses`](options.md#servicesgatetransportsnameaddresses) ·
[`interfaces`](options.md#servicesgatetransportsnameinterfaces) ·
[`network`](options.md#servicesgatetransportsnamenetwork) ·
[`requiredForReadiness`](options.md#servicesgatetransportsnamerequiredforreadiness) ·
[`type`](options.md#servicesgatetransportsnametype)

**`listeners.<name>`**

[`addresses`](options.md#servicesgatelistenersnameaddresses) ·
[`compressionLevel`](options.md#servicesgatelistenersnamecompressionlevel) ·
[`http1IdleTimeout`](options.md#servicesgatelistenersnamehttp1idletimeout) ·
[`http2IdleTimeout`](options.md#servicesgatelistenersnamehttp2idletimeout) ·
[`http3`](options.md#servicesgatelistenersnamehttp3) ·
[`interfaces`](options.md#servicesgatelistenersnameinterfaces) ·
[`openFirewall`](options.md#servicesgatelistenersnameopenfirewall) ·
[`port`](options.md#servicesgatelistenersnameport) ·
[`protocol`](options.md#servicesgatelistenersnameprotocol) ·
[`redirectPlainHTTP`](options.md#servicesgatelistenersnameredirectplainhttp) ·
[`requiredForReadiness`](options.md#servicesgatelistenersnamerequiredforreadiness) ·
[`transport`](options.md#servicesgatelistenersnametransport)

**`virtualHosts.<name>`**

[`access`](options.md#servicesgatevirtualhostsnameaccess) ·
[`forceSSL`](options.md#servicesgatevirtualhostsnameforcessl) ·
[`httpRedirectStatus`](options.md#servicesgatevirtualhostsnamehttpredirectstatus) ·
[`listeners`](options.md#servicesgatevirtualhostsnamelisteners) ·
[`locations`](options.md#servicesgatevirtualhostsnamelocations) ·
[`patterns`](options.md#servicesgatevirtualhostsnamepatterns) ·
[`publicOrigin`](options.md#servicesgatevirtualhostsnamepublicorigin) ·
[`redirectUnsafeMethods`](options.md#servicesgatevirtualhostsnameredirectunsafemethods) ·
[`routing.tablePrefixes`](options.md#servicesgatevirtualhostsnameroutingtableprefixes) ·
[`serverAliases`](options.md#servicesgatevirtualhostsnameserveraliases)

**`virtualHosts.<name>.tls`**

[`files`](options.md#servicesgatevirtualhostsnametlsfiles) ·
[`files.fullchainFile`](options.md#servicesgatevirtualhostsnametlsfilesfullchainfile) ·
[`files.keyFile`](options.md#servicesgatevirtualhostsnametlsfileskeyfile) ·
[`files.readGroup`](options.md#servicesgatevirtualhostsnametlsfilesreadgroup) ·
[`tailscale`](options.md#servicesgatevirtualhostsnametlstailscale) ·
[`trustBundleFile`](options.md#servicesgatevirtualhostsnametlstrustbundlefile) ·
[`enableACME`](options.md#servicesgatevirtualhostsnametlsenableacme) ·
[`useACMEHost`](options.md#servicesgatevirtualhostsnametlsuseacmehost)

**`virtualHosts.<host>.locations.<path>.metrics`**

[`allowAnonymousRemote`](options.md#servicesgatevirtualhostsnamelocationsnamemetricsallowanonymousremote) ·
[`granularity.latency`](options.md#servicesgatevirtualhostsnamelocationsnamemetricsgranularitylatency) ·
[`granularity.requests`](options.md#servicesgatevirtualhostsnamelocationsnamemetricsgranularityrequests) ·
[`include`](options.md#servicesgatevirtualhostsnamelocationsnamemetricsinclude) ·
[`inheritDefaults`](options.md#servicesgatevirtualhostsnamelocationsnamemetricsinheritdefaults) ·
[`virtualHosts`](options.md#servicesgatevirtualhostsnamelocationsnamemetricsvirtualhosts)

**`virtualHosts.<host>.locations.<path>`**

[`access`](options.md#servicesgatevirtualhostsnamelocationsnameaccess) ·
[`clientNetworks`](options.md#servicesgatevirtualhostsnamelocationsnameclientnetworks) ·
[`dropRequestHeaders`](options.md#servicesgatevirtualhostsnamelocationsnamedroprequestheaders) ·
[`excludePrefix`](options.md#servicesgatevirtualhostsnamelocationsnameexcludeprefix) ·
[`file`](options.md#servicesgatevirtualhostsnamelocationsnamefile) ·
[`file.downloadNameParameter`](options.md#servicesgatevirtualhostsnamelocationsnamefiledownloadnameparameter) ·
[`file.encodings`](options.md#servicesgatevirtualhostsnamelocationsnamefileencodings) ·
[`file.fallback`](options.md#servicesgatevirtualhostsnamelocationsnamefilefallback) ·
[`file.index`](options.md#servicesgatevirtualhostsnamelocationsnamefileindex) ·
[`file.preprocess`](options.md#servicesgatevirtualhostsnamelocationsnamefilepreprocess) ·
[`file.relative`](options.md#servicesgatevirtualhostsnamelocationsnamefilerelative) ·
[`file.root`](options.md#servicesgatevirtualhostsnamelocationsnamefileroot) ·
[`match`](options.md#servicesgatevirtualhostsnamelocationsnamematch) ·
[`maxBodyBytes`](options.md#servicesgatevirtualhostsnamelocationsnamemaxbodybytes) ·
[`originPolicy`](options.md#servicesgatevirtualhostsnamelocationsnameoriginpolicy) ·
[`passAuthorization`](options.md#servicesgatevirtualhostsnamelocationsnamepassauthorization) ·
[`proxyTo`](options.md#servicesgatevirtualhostsnamelocationsnameproxyto) ·
[`redirect`](options.md#servicesgatevirtualhostsnamelocationsnameredirect) ·
[`redirect.status`](options.md#servicesgatevirtualhostsnamelocationsnameredirectstatus) ·
[`redirect.target`](options.md#servicesgatevirtualhostsnamelocationsnameredirecttarget) ·
[`rejectCrossSite`](options.md#servicesgatevirtualhostsnamelocationsnamerejectcrosssite) ·
[`requestHeaders`](options.md#servicesgatevirtualhostsnamelocationsnamerequestheaders) ·
[`responseHeaders`](options.md#servicesgatevirtualhostsnamelocationsnameresponseheaders) ·
[`returnStatus`](options.md#servicesgatevirtualhostsnamelocationsnamereturnstatus) ·
[`rewrite`](options.md#servicesgatevirtualhostsnamelocationsnamerewrite) ·
[`rewrite.headers`](options.md#servicesgatevirtualhostsnamelocationsnamerewriteheaders) ·
[`rewrite.headers.remove`](options.md#servicesgatevirtualhostsnamelocationsnamerewriteheadersremove) ·
[`rewrite.headers.set`](options.md#servicesgatevirtualhostsnamelocationsnamerewriteheadersset) ·
[`rewrite.origin`](options.md#servicesgatevirtualhostsnamelocationsnamerewriteorigin) ·
[`rewrite.path`](options.md#servicesgatevirtualhostsnamelocationsnamerewritepath) ·
[`rewrite.query`](options.md#servicesgatevirtualhostsnamelocationsnamerewritequery) ·
[`rewrite.query.pass`](options.md#servicesgatevirtualhostsnamelocationsnamerewritequerypass) ·
[`rewrite.query.remove`](options.md#servicesgatevirtualhostsnamelocationsnamerewritequeryremove) ·
[`rewrite.query.set`](options.md#servicesgatevirtualhostsnamelocationsnamerewritequeryset) ·
[`rewrite.stripPrefix`](options.md#servicesgatevirtualhostsnamelocationsnamerewritestripprefix) ·
[`rewritePath`](options.md#servicesgatevirtualhostsnamelocationsnamerewritepath) ·
[`signedLink`](options.md#servicesgatevirtualhostsnamelocationsnamesignedlink) ·
[`strictCookies`](options.md#servicesgatevirtualhostsnamelocationsnamestrictcookies) ·
[`stripPrefix`](options.md#servicesgatevirtualhostsnamelocationsnamestripprefix) ·
[`unauthenticated`](options.md#servicesgatevirtualhostsnamelocationsnameunauthenticated) ·
[`upstreamOrigin`](options.md#servicesgatevirtualhostsnamelocationsnameupstreamorigin) ·
[`websocket`](options.md#servicesgatevirtualhostsnamelocationsnamewebsocket)

**`virtualHosts.<host>.patterns.*`**

Use `rewritePath` with captures for a regex proxy. Only literal locations can enable `stripPrefix`.

[`access`](options.md#servicesgatevirtualhostsnamepatternsaccess) ·
[`clientNetworks`](options.md#servicesgatevirtualhostsnamepatternsclientnetworks) ·
[`dropRequestHeaders`](options.md#servicesgatevirtualhostsnamepatternsdroprequestheaders) ·
[`excludePrefix`](options.md#servicesgatevirtualhostsnamepatternsexcludeprefix) ·
[`file`](options.md#servicesgatevirtualhostsnamepatternsfile) ·
[`file.downloadNameParameter`](options.md#servicesgatevirtualhostsnamepatternsfiledownloadnameparameter) ·
[`file.encodings`](options.md#servicesgatevirtualhostsnamepatternsfileencodings) ·
[`file.fallback`](options.md#servicesgatevirtualhostsnamepatternsfilefallback) ·
[`file.index`](options.md#servicesgatevirtualhostsnamepatternsfileindex) ·
[`file.preprocess`](options.md#servicesgatevirtualhostsnamepatternsfilepreprocess) ·
[`file.relative`](options.md#servicesgatevirtualhostsnamepatternsfilerelative) ·
[`file.root`](options.md#servicesgatevirtualhostsnamepatternsfileroot) ·
[`maxBodyBytes`](options.md#servicesgatevirtualhostsnamepatternsmaxbodybytes) ·
[`originPolicy`](options.md#servicesgatevirtualhostsnamepatternsoriginpolicy) ·
[`passAuthorization`](options.md#servicesgatevirtualhostsnamepatternspassauthorization) ·
[`proxyTo`](options.md#servicesgatevirtualhostsnamepatternsproxyto) ·
[`redirect`](options.md#servicesgatevirtualhostsnamepatternsredirect) ·
[`redirect.status`](options.md#servicesgatevirtualhostsnamepatternsredirectstatus) ·
[`redirect.target`](options.md#servicesgatevirtualhostsnamepatternsredirecttarget) ·
[`regex`](options.md#servicesgatevirtualhostsnamepatternsregex) ·
[`rejectCrossSite`](options.md#servicesgatevirtualhostsnamepatternsrejectcrosssite) ·
[`requestHeaders`](options.md#servicesgatevirtualhostsnamepatternsrequestheaders) ·
[`responseHeaders`](options.md#servicesgatevirtualhostsnamepatternsresponseheaders) ·
[`returnStatus`](options.md#servicesgatevirtualhostsnamepatternsreturnstatus) ·
[`rewrite`](options.md#servicesgatevirtualhostsnamepatternsrewrite) ·
[`rewrite.headers`](options.md#servicesgatevirtualhostsnamepatternsrewriteheaders) ·
[`rewrite.headers.remove`](options.md#servicesgatevirtualhostsnamepatternsrewriteheadersremove) ·
[`rewrite.headers.set`](options.md#servicesgatevirtualhostsnamepatternsrewriteheadersset) ·
[`rewrite.origin`](options.md#servicesgatevirtualhostsnamepatternsrewriteorigin) ·
[`rewrite.path`](options.md#servicesgatevirtualhostsnamepatternsrewritepath) ·
[`rewrite.query`](options.md#servicesgatevirtualhostsnamepatternsrewritequery) ·
[`rewrite.query.pass`](options.md#servicesgatevirtualhostsnamepatternsrewritequerypass) ·
[`rewrite.query.remove`](options.md#servicesgatevirtualhostsnamepatternsrewritequeryremove) ·
[`rewrite.query.set`](options.md#servicesgatevirtualhostsnamepatternsrewritequeryset) ·
[`rewrite.stripPrefix`](options.md#servicesgatevirtualhostsnamepatternsrewritestripprefix) ·
[`rewritePath`](options.md#servicesgatevirtualhostsnamepatternsrewritepath) ·
[`signedLink`](options.md#servicesgatevirtualhostsnamepatternssignedlink) ·
[`strictCookies`](options.md#servicesgatevirtualhostsnamepatternsstrictcookies) ·
[`stripPrefix`](options.md#servicesgatevirtualhostsnamepatternsstripprefix) ·
[`unauthenticated`](options.md#servicesgatevirtualhostsnamepatternsunauthenticated) ·
[`upstreamOrigin`](options.md#servicesgatevirtualhostsnamepatternsupstreamorigin) ·
[`websocket`](options.md#servicesgatevirtualhostsnamepatternswebsocket)

**`accessPolicies.<name>`**

[`forwardAuth`](options.md#servicesgateaccesspoliciesnameforwardauth) ·
[`forwardAuth.checkUrl`](options.md#servicesgateaccesspoliciesnameforwardauthcheckurl) ·
[`forwardAuth.loginPath`](options.md#servicesgateaccesspoliciesnameforwardauthloginpath) ·
[`forwardAuth.unixSocket`](options.md#servicesgateaccesspoliciesnameforwardauthunixsocket) ·
[`oidc`](options.md#servicesgateaccesspoliciesnameoidc) ·
[`oidc.allow`](options.md#servicesgateaccesspoliciesnameoidcallow) ·
[`oidc.provider`](options.md#servicesgateaccesspoliciesnameoidcprovider) ·
[`passIdentity`](options.md#servicesgateaccesspoliciesnamepassidentity)

**`oidc.providers.<name>`**

[`claims`](options.md#servicesgateoidcprovidersnameclaims) ·
[`claims.<name>.source`](options.md#servicesgateoidcprovidersnameclaimsnamesource) ·
[`claims.<name>.type`](options.md#servicesgateoidcprovidersnameclaimsnametype) ·
[`claims.<name>.requiresScopes`](options.md#servicesgateoidcprovidersnameclaimsnamerequiresscopes) ·
[`claimsRequest`](options.md#servicesgateoidcprovidersnameclaimsrequest) ·
[`clientId`](options.md#servicesgateoidcprovidersnameclientid) ·
[`clientSecretFile`](options.md#servicesgateoidcprovidersnameclientsecretfile) ·
[`groupsClaim`](options.md#servicesgateoidcprovidersnamegroupsclaim) ·
[`issuer`](options.md#servicesgateoidcprovidersnameissuer) ·
[`scopes`](options.md#servicesgateoidcprovidersnamescopes) ·
[`sharedCallback`](options.md#servicesgateoidcprovidersnamesharedcallback) ·
[`sharedCallback.host`](options.md#servicesgateoidcprovidersnamesharedcallbackhost) ·
[`sharedCallback.path`](options.md#servicesgateoidcprovidersnamesharedcallbackpath) ·
[`signingAlgorithm`](options.md#servicesgateoidcprovidersnamesigningalgorithm)

**`oidc.providers.<name>.session`**

[`idleTimeout`](options.md#servicesgateoidcprovidersnamesessionidletimeout) ·
[`maxAge`](options.md#servicesgateoidcprovidersnamesessionmaxage) ·
[`refresh.enable`](options.md#servicesgateoidcprovidersnamesessionrefreshenable) ·
[`refresh.beforeExpiry`](options.md#servicesgateoidcprovidersnamesessionrefreshbeforeexpiry)

**`upstreams.<name>`**

[`connectTimeout`](options.md#servicesgateupstreamsnameconnecttimeout) ·
[`credentials`](options.md#servicesgateupstreamsnamecredentials) ·
[`credentials.<name>.file`](options.md#servicesgateupstreamsnamecredentialsnamefile) ·
[`endpoints`](options.md#servicesgateupstreamsnameendpoints) ·
[`hostHeader`](options.md#servicesgateupstreamsnamehostheader) ·
[`ioTimeout`](options.md#servicesgateupstreamsnameiotimeout) ·
[`keepaliveTimeout`](options.md#servicesgateupstreamsnamekeepalivetimeout) ·
[`protocol`](options.md#servicesgateupstreamsnameprotocol) ·
[`tls.caFile`](options.md#servicesgateupstreamsnametlscafile) ·
[`tls.serverName`](options.md#servicesgateupstreamsnametlsservername) ·
[`websocketIoTimeout`](options.md#servicesgateupstreamsnamewebsocketiotimeout)

**`upstreams.<name>.endpoints.*`**

[`address`](options.md#servicesgateupstreamsnameendpointsaddress) ·
[`port`](options.md#servicesgateupstreamsnameendpointsport) ·
[`systemdSocket`](options.md#servicesgateupstreamsnameendpointssystemdsocket) ·
[`unix`](options.md#servicesgateupstreamsnameendpointsunix)

**`signedLinks.<name>`**

[`format`](options.md#servicesgatesignedlinksnameformat) ·
[`secretFile`](options.md#servicesgatesignedlinksnamesecretfile)

</details>

## Examples

[Local page](../examples/localhost.nix) · [Public HTTPS](../examples/https.nix) · [OIDC dashboard](../example-proxy.nix) · [Tailscale](../examples/tailscale.nix)

Pick **one** module and save it as `proxy.nix` next to your flake.
[Getting started](getting-started.md) walks through the flake input,
module imports, build and activation.

### 1. Serve a page on localhost

[Use localhost.nix](../examples/localhost.nix) to try Gate without DNS, a
certificate or a backend. Nix writes a small text file into the store. Gate
serves it on `127.0.0.1:8080` without opening the firewall.

[Check the three responses](getting-started.md#4-switch-and-check-the-site)
after switching. Three optional modules extend that same local site.
[Serve a directory](https://peigongdsd.github.io/gate/guides/static-site/),
[start a backend on demand](https://peigongdsd.github.io/gate/guides/socket-activation/)
or [add a Prometheus scrape job](https://peigongdsd.github.io/gate/guides/prometheus/).

### 2. Publish a dashboard with HTTPS

[Use https.nix](../examples/https.nix) for a **public** app listening on
`127.0.0.1:3000`. Replace `app.example.net` throughout, set the ACME contact
email and provision the Cloudflare DNS token at `/run/secrets/cloudflare-dns`.
Point the hostname at your server. The module opens TCP ports 80 and 443.

HTTP redirects to HTTPS. The dashboard accepts WebSocket upgrades. Gate
answers `/healthz` itself. Test `/` to check the dashboard too. NixOS ACME
handles DNS-01 and asks Gate to reload the certificate on renewal.

### 3. Require sign-in and restrict the admin page

[Use example-proxy.nix](../example-proxy.nix) for the same dashboard with
native OIDC. Make the DNS and certificate changes from example 2, set the
issuer and client ID, and put the client secret in `/run/secrets/dashboard-oidc`.
Register `https://app.example.net/_gate/oidc/callback` with your actual hostname.
This example expects a group array in the signed ID token. If your
provider returns groups at UserInfo, use a [typed claim](iap.md#authorize-by-other-claims)
and select it by name in the policy.

| Request | Result |
| --- | --- |
| Browser opens `/` while signed out | Redirect to sign-in |
| Signed-out client calls `/api` | 401 |
| Signed-in employee opens `/admin` | Allowed if also in `operators` or `admins`, otherwise 403 |
| Anyone requests exactly `/healthz` | 204 |

The `/admin` rule replaces the host rule. Include every required group in
that rule. See [group policies](operations.md#group-policies) and
[session renewal](operations.md#session-renewal) for when changes take effect.

### 4. Serve Prometheus over Tailscale

[Use tailscale.nix](../examples/tailscale.nix) to run Prometheus on loopback
and publish its UI through the Tailscale interface. Replace `host` with
the machine's full MagicDNS name. Join the tailnet and enable Tailscale
HTTPS certificates. Gate uses the port declared by the Prometheus module.

The listener opens TCP port 443 on the Tailscale interface. With
`access = "public";`, anyone who can reach that listener can read the UI.
Use tailnet grants or a Gate policy to restrict access. See
[Tailscale listeners and certificates](operations.md#tailscale-listeners-and-certificates)
for interface and certificate requirements.

## Further reading

- [Operations](operations.md) covers inspection, timeouts, deployment and migration.
- [Design](../DESIGN.md) follows a Nix declaration through compilation and startup.
- [Routing specification](tdfa-spec.md) defines route precedence and capture semantics.
- [Testing](../CONTRIBUTING.md) explains the flake checks and benchmarks.
