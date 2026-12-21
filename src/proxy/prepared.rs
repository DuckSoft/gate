//! Startup credential loading, validation, and pre-encoding for upstream
//! request transformations (Issue #42).
//!
//! Secret material lives exclusively in `PreparedRoute` (`query_suffix` and
//! `HeaderValue`s marked `set_sensitive(true)`). Diagnostics identify only the
//! host, route, pool, credential name, or field name — never secret bytes.

use crate::model::*;
use crate::proxy::transform::{
    self, HeaderClass, MAX_CREDENTIAL_BYTES, MAX_QUERY_NAME_BYTES, MAX_TARGET_BYTES,
};
use anyhow::{bail, ensure, Result};
use http::{header::HeaderName, HeaderValue};
use std::{
    collections::{HashMap, HashSet},
    ffi::OsStr,
    fs::File,
    io::Read,
    path::{Path, PathBuf},
};

pub(crate) struct PreparedRoute {
    pub(crate) query_suffix: Vec<u8>,
    pub(crate) remove: Vec<HeaderName>,
    pub(crate) set: Vec<(HeaderName, HeaderValue)>,
    pub(crate) origin: Option<HeaderValue>,
}

impl std::fmt::Debug for PreparedRoute {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PreparedRoute")
            .field("query_suffix_len", &self.query_suffix.len())
            .field("remove", &self.remove)
            .field("set_len", &self.set.len())
            .field("has_origin", &self.origin.is_some())
            .finish()
    }
}

#[derive(Debug, Default)]
pub(crate) struct PreparedRewrites {
    hosts: Vec<Vec<Option<PreparedRoute>>>,
}

impl PreparedRewrites {
    pub(crate) fn load() -> Result<Self> {
        let dir = std::env::var_os("CREDENTIALS_DIRECTORY").map(PathBuf::from);
        Self::load_site(&crate::site::SITE, dir.as_deref())
    }

    pub(crate) fn load_site(site: &Site, cred_dir: Option<&Path>) -> Result<Self> {
        let mut raw_cache: HashMap<(usize, usize), Vec<u8>> = HashMap::new();
        let mut hosts = Vec::with_capacity(site.hosts.len());
        for host in site.hosts {
            let mut routes = Vec::with_capacity(host.routes.len());
            for route in host.routes {
                let prepared = match &route.action {
                    Action::Proxy { pool, rewrite } => Some(prepare_route(
                        site,
                        host.name,
                        route,
                        *pool,
                        rewrite,
                        cred_dir,
                        &mut raw_cache,
                    )?),
                    _ => None,
                };
                routes.push(prepared);
            }
            hosts.push(routes);
        }
        Ok(Self { hosts })
    }

    pub(crate) fn route(&self, host: HostId, route: RouteId) -> Option<&PreparedRoute> {
        self.hosts
            .get(host.0)
            .and_then(|r| r.get(route.0 as usize))
            .and_then(Option::as_ref)
    }
}

fn valid_query_name(name: &str) -> bool {
    let bytes = name.as_bytes();
    !bytes.is_empty()
        && bytes.len() <= MAX_QUERY_NAME_BYTES
        && bytes
            .iter()
            .all(|&b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'_' | b'~'))
}

/// Offline static checks on a proxy route's `Rewrite` (usable without runtime
/// credential files in `configured_routing_tables_compile`).
pub(crate) fn validate_static_rewrite(
    site: &Site,
    host: &str,
    route: &Route,
    pool: PoolId,
    rewrite: &Rewrite,
) -> Result<()> {
    ensure!(
        pool.0 < site.pools.len(),
        "host {host} route {}: upstream pool index out of range",
        route.path
    );
    let pool_def = &site.pools[pool.0];
    let mut removed_lower: HashSet<String> = HashSet::new();
    for &name in rewrite.headers.remove {
        ensure!(
            transform::classify_header(name.as_bytes()) != HeaderClass::Reserved,
            "host {host} route {}: reserved header cannot be removed ({name})",
            route.path
        );
        HeaderName::from_bytes(name.as_bytes()).map_err(|_| {
            anyhow::anyhow!(
                "host {host} route {}: invalid header name in remove ({name})",
                route.path
            )
        })?;
        let lower = name.to_ascii_lowercase();
        ensure!(
            removed_lower.insert(lower),
            "host {host} route {}: duplicate header removal ({name})",
            route.path
        );
    }

    if let Some(origin) = rewrite.headers.origin {
        ensure!(
            transform::valid_header_value(origin.as_bytes()),
            "host {host} route {}: invalid upstream origin header value",
            route.path
        );
        HeaderValue::from_str(origin).map_err(|_| {
            anyhow::anyhow!(
                "host {host} route {}: invalid upstream origin header value",
                route.path
            )
        })?;
    }

    let mut set_lower: HashSet<String> = HashSet::new();
    for assign in rewrite.headers.set {
        let class = transform::classify_header(assign.name.as_bytes());
        match (class, assign.value) {
            (HeaderClass::Application, _) => {}
            (HeaderClass::AuthOnly, HeaderValueSpec::Credential { .. }) => {
                ensure!(
                    !route.pass_authorization,
                    "host {host} route {}: Authorization assignment conflicts with passAuthorization",
                    route.path
                );
            }
            (HeaderClass::AuthOnly, HeaderValueSpec::Literal(_)) => {
                bail!(
                    "host {host} route {}: Authorization header requires an upstream credential",
                    route.path
                );
            }
            (HeaderClass::RemoveOnly, _) | (HeaderClass::Reserved, _) => {
                bail!(
                    "host {host} route {}: header cannot be assigned ({})",
                    route.path,
                    assign.name
                );
            }
        }
        HeaderName::from_bytes(assign.name.as_bytes()).map_err(|_| {
            anyhow::anyhow!(
                "host {host} route {}: invalid header name ({})",
                route.path,
                assign.name
            )
        })?;
        let lower = assign.name.to_ascii_lowercase();
        ensure!(
            !removed_lower.contains(&lower),
            "host {host} route {}: header both removed and assigned ({})",
            route.path,
            assign.name
        );
        ensure!(
            set_lower.insert(lower),
            "host {host} route {}: duplicate header assignment ({})",
            route.path,
            assign.name
        );
        match assign.value {
            HeaderValueSpec::Literal(v) => {
                ensure!(
                    transform::valid_header_value(v.as_bytes()),
                    "host {host} route {}: invalid header value for {}",
                    route.path,
                    assign.name
                );
                HeaderValue::from_str(v).map_err(|_| {
                    anyhow::anyhow!(
                        "host {host} route {}: invalid header value for {}",
                        route.path,
                        assign.name
                    )
                })?;
            }
            HeaderValueSpec::Credential { id, prefix } => {
                ensure!(
                    id.0 < pool_def.credentials.len(),
                    "host {host} route {}: header {} references unknown credential",
                    route.path,
                    assign.name
                );
                ensure!(
                    route.policy.is_some(),
                    "host {host} route {}: header credential {} requires a non-public access policy",
                    route.path,
                    assign.name
                );
                ensure!(
                    transform::valid_header_prefix(prefix.as_bytes()),
                    "host {host} route {}: invalid prefix on header credential {}",
                    route.path,
                    assign.name
                );
            }
        }
    }

    if let QueryPlan::Edit {
        selection,
        set,
        assigned_packed,
    } = rewrite.query
    {
        let sel_packed = match selection {
            Selection::All => "",
            Selection::Only(s) | Selection::Except(s) => s,
        };
        let mut sel_set: HashSet<&str> = HashSet::new();
        if !sel_packed.is_empty() {
            for k in sel_packed.split('&') {
                ensure!(
                    valid_query_name(k) && sel_set.insert(k),
                    "host {host} route {}: invalid or duplicate query selection name",
                    route.path
                );
            }
        }
        let mut assigned_keys: Vec<&str> = Vec::with_capacity(set.len());
        let mut assigned_set: HashSet<&str> = HashSet::new();
        for assign in set {
            ensure!(
                valid_query_name(assign.key) && assigned_set.insert(assign.key),
                "host {host} route {}: invalid or duplicate query assignment ({})",
                route.path,
                assign.key
            );
            ensure!(
                !sel_set.contains(assign.key),
                "host {host} route {}: query parameter {} cannot overlap with pass/remove",
                route.path,
                assign.key
            );
            assigned_keys.push(assign.key);
            if let Value::Credential(id) = assign.value {
                ensure!(
                    id.0 < pool_def.credentials.len(),
                    "host {host} route {}: query {} references unknown credential",
                    route.path,
                    assign.key
                );
                ensure!(
                    route.policy.is_some(),
                    "host {host} route {}: query credential {} requires a non-public access policy",
                    route.path,
                    assign.key
                );
                ensure!(
                    matches!(selection, Selection::Only(_)),
                    "host {host} route {}: query credential {} requires explicit query.pass",
                    route.path,
                    assign.key
                );
            }
        }
        ensure!(
            assigned_packed == assigned_keys.join("&"),
            "host {host} route {}: assigned_packed does not match query set keys",
            route.path
        );
    }

    Ok(())
}

fn load_raw_credential<'a>(
    pool: &Pool,
    pool_idx: usize,
    cred_id: CredentialId,
    cred_dir: Option<&Path>,
    cache: &'a mut HashMap<(usize, usize), Vec<u8>>,
) -> Result<&'a [u8]> {
    let key = (pool_idx, cred_id.0);
    if let std::collections::hash_map::Entry::Vacant(slot) = cache.entry(key) {
        let cred = &pool.credentials[cred_id.0];
        let dir = cred_dir.ok_or_else(|| {
            anyhow::anyhow!(
                "missing CREDENTIALS_DIRECTORY for upstream {} credential {}",
                pool.name,
                cred.name
            )
        })?;
        // Ensure cred.credential is a single path segment without traversal.
        let file_name = Path::new(cred.credential);
        ensure!(
            file_name.file_name() == Some(OsStr::new(cred.credential))
                && !cred.credential.is_empty(),
            "invalid credential identifier for upstream {} credential {}",
            pool.name,
            cred.name
        );
        let path = dir.join(file_name);
        let file = File::open(&path).map_err(|e| {
            anyhow::anyhow!(
                "failed to open credential {} for upstream {}: {}",
                cred.name,
                pool.name,
                e.kind()
            )
        })?;
        let mut raw = Vec::new();
        // Read at most MAX_CREDENTIAL_BYTES + 3 bytes (+2 for trailing CRLF, +1 to detect overflow).
        let cap = (MAX_CREDENTIAL_BYTES + 3) as u64;
        file.take(cap).read_to_end(&mut raw).map_err(|e| {
            anyhow::anyhow!(
                "failed to read credential {} for upstream {}: {}",
                cred.name,
                pool.name,
                e.kind()
            )
        })?;
        ensure!(
            raw.len() <= MAX_CREDENTIAL_BYTES + 2,
            "credential {} for upstream {} exceeds {} bytes",
            cred.name,
            pool.name,
            MAX_CREDENTIAL_BYTES
        );
        // Credential files must be valid UTF-8 (redacted error — never echo content).
        ensure!(
            std::str::from_utf8(&raw).is_ok(),
            "credential {} for upstream {} is not valid UTF-8",
            cred.name,
            pool.name
        );
        slot.insert(raw);
    }
    Ok(cache[&key].as_slice())
}

fn validated_credential<'a>(
    raw: &'a [u8],
    for_header: bool,
    pool_name: &str,
    cred_name: &str,
) -> Result<&'a [u8]> {
    let Some(len) = transform::validate_credential_len(raw, for_header) else {
        let kind = if for_header { "header" } else { "query" };
        bail!(
            "credential {cred_name} for upstream {pool_name} failed {kind} validation (empty, >{MAX_CREDENTIAL_BYTES} bytes, or invalid bytes/whitespace)"
        );
    };
    Ok(&raw[..len])
}

fn min_path_len(path: ProxyPath) -> usize {
    match path {
        ProxyPath::Preserve | ProxyPath::Strip(_) => 1,
        ProxyPath::Rewrite(template) => {
            if !template.contains('$') && !template.contains("{path}") {
                crate::routing::canon(template)
                    .map(|p| p.len())
                    .unwrap_or(1)
            } else {
                1
            }
        }
    }
}

fn prepare_route(
    site: &Site,
    host: &str,
    route: &Route,
    pool_id: PoolId,
    rewrite: &Rewrite,
    cred_dir: Option<&Path>,
    cache: &mut HashMap<(usize, usize), Vec<u8>>,
) -> Result<PreparedRoute> {
    validate_static_rewrite(site, host, route, pool_id, rewrite)?;
    let pool = &site.pools[pool_id.0];

    let mut remove = Vec::with_capacity(rewrite.headers.remove.len());
    for &name in rewrite.headers.remove {
        remove.push(HeaderName::from_bytes(name.as_bytes()).map_err(|_| {
            anyhow::anyhow!(
                "host {host} route {}: invalid header name ({name})",
                route.path
            )
        })?);
    }

    let origin = match rewrite.headers.origin {
        Some(o) => Some(HeaderValue::from_str(o).map_err(|_| {
            anyhow::anyhow!(
                "host {host} route {}: invalid upstream origin value",
                route.path
            )
        })?),
        None => None,
    };

    let mut set = Vec::with_capacity(rewrite.headers.set.len());
    for assign in rewrite.headers.set {
        let name = HeaderName::from_bytes(assign.name.as_bytes()).map_err(|_| {
            anyhow::anyhow!(
                "host {host} route {}: invalid header name ({})",
                route.path,
                assign.name
            )
        })?;
        let val = match assign.value {
            HeaderValueSpec::Literal(v) => HeaderValue::from_str(v).map_err(|_| {
                anyhow::anyhow!(
                    "host {host} route {}: invalid header value for {}",
                    route.path,
                    assign.name
                )
            })?,
            HeaderValueSpec::Credential { id, prefix } => {
                let raw = load_raw_credential(pool, pool_id.0, id, cred_dir, cache)?;
                let cred_name = pool.credentials[id.0].name;
                let trimmed = validated_credential(raw, true, pool.name, cred_name)?;
                let mut combined = Vec::with_capacity(prefix.len() + trimmed.len());
                combined.extend_from_slice(prefix.as_bytes());
                combined.extend_from_slice(trimmed);
                ensure!(
                    transform::valid_header_value(&combined),
                    "host {host} route {}: assembled header value for {} is invalid",
                    route.path,
                    assign.name
                );
                let mut hv = HeaderValue::from_bytes(&combined).map_err(|_| {
                    anyhow::anyhow!(
                        "host {host} route {}: assembled header value for {} is invalid",
                        route.path,
                        assign.name
                    )
                })?;
                hv.set_sensitive(true);
                hv
            }
        };
        set.push((name, val));
    }

    let mut query_suffix = Vec::new();
    if let QueryPlan::Edit { set: qset, .. } = rewrite.query {
        for assign in qset {
            if !query_suffix.is_empty() {
                query_suffix.push(b'&');
            }
            query_suffix.extend_from_slice(assign.key.as_bytes());
            query_suffix.push(b'=');
            let encoded = match assign.value {
                Value::Literal(v) => transform::percent_encode_component(v.as_bytes()),
                Value::Credential(id) => {
                    let raw = load_raw_credential(pool, pool_id.0, id, cred_dir, cache)?;
                    let cred_name = pool.credentials[id.0].name;
                    let trimmed = validated_credential(raw, false, pool.name, cred_name)?;
                    transform::percent_encode_component(trimmed)
                }
            };
            query_suffix.extend_from_slice(&encoded);
        }
    }

    if rewrite.is_edited() {
        let min_path = min_path_len(rewrite.path);
        ensure!(
            transform::checked_target_len(min_path, 0, query_suffix.len(), MAX_TARGET_BYTES)
                .is_some(),
            "host {host} route {}: configured target exceeds {} bytes",
            route.path,
            MAX_TARGET_BYTES
        );
    }

    Ok(PreparedRoute {
        query_suffix,
        remove,
        set,
        origin,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proxy::transform::{SelectionMode, TargetError};

    struct TempCredDir(PathBuf);

    impl TempCredDir {
        fn new(tag: &str) -> Self {
            use std::sync::atomic::{AtomicU64, Ordering};
            static NEXT: AtomicU64 = AtomicU64::new(0);
            let n = NEXT.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "gate-prepared-test-{}-{tag}-{n}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }

        fn write(&self, name: &str, bytes: &[u8]) {
            std::fs::write(self.0.join(name), bytes).unwrap();
        }
    }

    impl Drop for TempCredDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn leak_site(pool: Pool, route: Route) -> &'static Site {
        let pools: &'static [Pool] = Box::leak(vec![pool].into_boxed_slice());
        let routes: &'static [Route] = Box::leak(vec![route].into_boxed_slice());
        let host = Host {
            name: "test.example",
            origin: "https://test.example",
            callbacks: &[],
            aliases: &[],
            redirect_http: false,
            redirect_unsafe: false,
            redirect_status: 308,
            certificate: None,
            acme_webroot: None,
            table_prefixes: &[],
            routes,
        };
        let hosts: &'static [Host] = Box::leak(vec![host].into_boxed_slice());
        let policies: &'static [Policy] = Box::leak(
            vec![Policy {
                name: "staff",
                backend: AuthBackend::Forward {
                    check: "http://127.0.0.1:9000/check",
                    socket: None,
                    login: "/login",
                },
                identity: false,
            }]
            .into_boxed_slice(),
        );
        Box::leak(Box::new(Site {
            access_log: false,
            listeners: &[],
            hosts,
            pools,
            providers: &[],
            policies,
            networks: &[],
        }))
    }

    fn base_pool(creds: &'static [PoolCredential]) -> Pool {
        Pool {
            name: "api",
            endpoints: &[Endpoint::Tcp("127.0.0.1", 8080)],
            credentials: creds,
            sni: None,
            ca: None,
            authority: None,
            connect: 5,
            idle: 60,
            keepalive: 60,
            ws_idle: 3600,
        }
    }

    fn proxy_route(policy: Option<PolicyId>, rewrite: Rewrite) -> Route {
        let mut r = crate::routing::fixture::route(
            "/api",
            RouteMatch::Prefix,
            Action::Proxy {
                pool: PoolId(0),
                rewrite,
            },
        );
        r.policy = policy;
        r
    }

    #[test]
    fn header_classification_covers_all_classes_and_invalid_tokens() {
        for name in [
            "Host",
            "content-length",
            "Transfer-Encoding",
            "Connection",
            "Keep-Alive",
            "Upgrade",
            "TE",
            "Trailer",
            "Expect",
            "Forwarded",
            "X-Real-IP",
            "X-User",
            "X-Email",
            "Origin",
            "Proxy-Authorization",
            "Sec-WebSocket-Key",
            "X-Forwarded-For",
            "X-Auth-Request-User",
            "X-Gate-Internal",
        ] {
            assert_eq!(
                transform::classify_header(name.as_bytes()),
                HeaderClass::Reserved,
                "{name}"
            );
        }
        assert_eq!(
            transform::classify_header(b"Cookie"),
            HeaderClass::RemoveOnly
        );
        assert_eq!(
            transform::classify_header(b"cookie"),
            HeaderClass::RemoveOnly
        );
        assert_eq!(
            transform::classify_header(b"Authorization"),
            HeaderClass::AuthOnly
        );
        assert_eq!(
            transform::classify_header(b"AUTHORIZATION"),
            HeaderClass::AuthOnly
        );
        for app in ["X-Api-Key", "Accept", "X-Custom-123"] {
            assert_eq!(
                transform::classify_header(app.as_bytes()),
                HeaderClass::Application,
                "{app}"
            );
        }
        for bad in [b"".as_slice(), b"X_Bad", b"X Bad", b"X\r\n", b"caf\xc3\xa9"] {
            assert_eq!(transform::classify_header(bad), HeaderClass::Reserved);
        }
    }

    #[test]
    fn header_value_prefix_and_credential_validation_edges() {
        assert!(transform::valid_header_value(b"abc"));
        assert!(transform::valid_header_value(b"Bearer tok\ten"));
        assert!(!transform::valid_header_value(b""));
        assert!(!transform::valid_header_value(b" abc"));
        assert!(!transform::valid_header_value(b"abc "));
        assert!(!transform::valid_header_value(b"\tabc"));
        assert!(!transform::valid_header_value(b"abc\t"));
        assert!(!transform::valid_header_value(b"a\nb"));
        assert!(!transform::valid_header_value(b"a\x7fb"));
        assert!(!transform::valid_header_value("café".as_bytes()));

        assert!(transform::valid_header_prefix(b""));
        assert!(transform::valid_header_prefix(b"Bearer "));
        assert!(transform::valid_header_prefix(b"Token\t"));
        assert!(!transform::valid_header_prefix(b" Bearer "));
        assert!(!transform::valid_header_prefix(b"\tBearer "));
        assert!(!transform::valid_header_prefix(b"Bad\r\n"));

        // Single trailing \n or \r\n stripped; second newline fails.
        assert_eq!(
            transform::validate_credential_len(b"secret\n", true),
            Some(6)
        );
        assert_eq!(
            transform::validate_credential_len(b"secret\r\n", true),
            Some(6)
        );
        assert_eq!(
            transform::validate_credential_len(b"secret\n\n", true),
            None
        );
        assert_eq!(transform::validate_credential_len(b"\n", true), None);
        assert_eq!(transform::validate_credential_len(b" secret\n", true), None);
        assert_eq!(transform::validate_credential_len(b"secret \n", true), None);
        // Query credentials allow UTF-8 bytes >= 0x80 and internal spaces, reject C0/DEL.
        assert_eq!(
            transform::validate_credential_len("café key\n".as_bytes(), false),
            Some("café key".len())
        );
        assert_eq!(
            transform::validate_credential_len(b"bad\x00key", false),
            None
        );
        assert_eq!(
            transform::validate_credential_len(b"bad\x7fkey", false),
            None
        );
        // 4096-byte ceiling after newline trim.
        let mut exact = vec![b'a'; MAX_CREDENTIAL_BYTES];
        exact.extend_from_slice(b"\r\n");
        assert_eq!(
            transform::validate_credential_len(&exact, true),
            Some(MAX_CREDENTIAL_BYTES)
        );
        let too_big = vec![b'a'; MAX_CREDENTIAL_BYTES + 1];
        assert_eq!(transform::validate_credential_len(&too_big, true), None);
        assert_eq!(transform::validate_credential_len(&too_big, false), None);
    }

    #[test]
    fn percent_encoding_query_retention_and_target_assembly() {
        assert_eq!(
            transform::percent_encode_component(b"AZaz09-._~"),
            b"AZaz09-._~"
        );
        assert_eq!(
            transform::percent_encode_component("a&b=c+d %é".as_bytes()),
            b"a%26b%3Dc%2Bd%20%25%C3%A9"
        );

        // Mode 3: preserves order, duplicates, raw values, decodes name once, keeps '+' as '+'.
        let retained = transform::retain_query(
            b"&&%61=1+2%2f3&b=keep&a=dup&flag&secret=override&&a+b=plus",
            SelectionMode::Only,
            b"a&a+b&flag&secret",
            b"secret",
        )
        .unwrap();
        assert_eq!(retained, b"%61=1+2%2f3&a=dup&flag&a+b=plus");

        // Except mode drops listed keys and assigned keys.
        let excepted = transform::retain_query(
            b"keep=1&drop=2&%64rop=3&api_key=client",
            SelectionMode::Except,
            b"drop",
            b"api_key",
        )
        .unwrap();
        assert_eq!(excepted, b"keep=1");

        // Malformed query names fail with InvalidInput.
        for bad in [
            b"=foo".as_slice(),
            b"ok=1&=bad",
            b"%2=1",
            b"%ZZ=1",
            b"bad%2g=1",
        ] {
            assert_eq!(
                transform::retain_query(bad, SelectionMode::All, b"", b""),
                Err(TargetError::InvalidInput),
                "{:?}",
                String::from_utf8_lossy(bad)
            );
        }

        // Bounded target length and assembly.
        assert_eq!(
            transform::checked_target_len(usize::MAX, 1, 0, MAX_TARGET_BYTES),
            None
        );
        assert_eq!(
            transform::assemble_target(b"/p", b"", b"", MAX_TARGET_BYTES).unwrap(),
            b"/p"
        );
        assert_eq!(
            transform::assemble_target(b"/p", b"a=1", b"", MAX_TARGET_BYTES).unwrap(),
            b"/p?a=1"
        );
        assert_eq!(
            transform::assemble_target(b"/p", b"", b"k=v", MAX_TARGET_BYTES).unwrap(),
            b"/p?k=v"
        );
        assert_eq!(
            transform::assemble_target(b"/p", b"a=1", b"k=v", MAX_TARGET_BYTES).unwrap(),
            b"/p?a=1&k=v"
        );
        let max_path = vec![b'a'; MAX_TARGET_BYTES];
        assert_eq!(
            transform::assemble_target(&max_path, b"", b"", MAX_TARGET_BYTES)
                .unwrap()
                .len(),
            MAX_TARGET_BYTES
        );
        assert_eq!(
            transform::assemble_target(&max_path, b"", b"k=1", MAX_TARGET_BYTES),
            Err(TargetError::TooLong)
        );
    }

    #[test]
    fn prepared_rewrites_loads_sensitive_credentials_and_redacts_secrets() {
        let dir = TempCredDir::new("ok");
        let secret_hdr = "SUPER_SECRET_HDR_TOKEN_991";
        let secret_q = "SUPER_SECRET_Q&VAL=42+";
        dir.write("upcred-0-0", format!("{secret_hdr}\r\n").as_bytes());
        dir.write("upcred-0-1", format!("{secret_q}\n").as_bytes());

        let creds: &'static [PoolCredential] = Box::leak(
            vec![
                PoolCredential {
                    name: "bearer",
                    credential: "upcred-0-0",
                },
                PoolCredential {
                    name: "apiKey",
                    credential: "upcred-0-1",
                },
            ]
            .into_boxed_slice(),
        );
        let qset: &'static [QueryAssignment] = Box::leak(
            vec![
                QueryAssignment {
                    key: "key",
                    value: Value::Credential(CredentialId(1)),
                },
                QueryAssignment {
                    key: "mode",
                    value: Value::Literal("v1"),
                },
            ]
            .into_boxed_slice(),
        );
        let hset: &'static [HeaderAssignment] = Box::leak(
            vec![
                HeaderAssignment {
                    name: "Authorization",
                    value: HeaderValueSpec::Credential {
                        id: CredentialId(0),
                        prefix: "Bearer ",
                    },
                },
                HeaderAssignment {
                    name: "X-Static",
                    value: HeaderValueSpec::Literal("ok"),
                },
            ]
            .into_boxed_slice(),
        );
        let site = leak_site(
            base_pool(creds),
            proxy_route(
                Some(PolicyId(0)),
                Rewrite {
                    path: ProxyPath::Preserve,
                    query: QueryPlan::Edit {
                        selection: Selection::Only("q"),
                        set: qset,
                        assigned_packed: "key&mode",
                    },
                    headers: HeaderPlan {
                        remove: &["Cookie"],
                        set: hset,
                        origin: Some("https://upstream.internal"),
                    },
                },
            ),
        );

        let prepared = PreparedRewrites::load_site(site, Some(&dir.0)).unwrap();
        let route = prepared.route(HostId(0), RouteId(0)).unwrap();
        assert_eq!(
            route.query_suffix,
            b"key=SUPER_SECRET_Q%26VAL%3D42%2B&mode=v1"
        );
        assert_eq!(route.set.len(), 2);
        assert_eq!(route.set[0].0, HeaderName::from_static("authorization"));
        assert_eq!(
            route.set[0].1.to_str().unwrap(),
            format!("Bearer {secret_hdr}")
        );
        assert!(route.set[0].1.is_sensitive());
        assert!(!route.set[1].1.is_sensitive());

        // Redacted Debug never exposes secret material.
        let dbg = format!("{prepared:?} {route:?}");
        assert!(!dbg.contains(secret_hdr), "secret leaked in debug: {dbg}");
        assert!(
            !dbg.contains("SUPER_SECRET_Q"),
            "secret leaked in debug: {dbg}"
        );
    }

    #[test]
    fn prepared_rewrites_rejects_bad_credentials_without_leaking_values() {
        let creds: &'static [PoolCredential] = Box::leak(
            vec![PoolCredential {
                name: "tok",
                credential: "upcred-0-0",
            }]
            .into_boxed_slice(),
        );
        let hset: &'static [HeaderAssignment] = Box::leak(
            vec![HeaderAssignment {
                name: "Authorization",
                value: HeaderValueSpec::Credential {
                    id: CredentialId(0),
                    prefix: "Bearer ",
                },
            }]
            .into_boxed_slice(),
        );
        let site = leak_site(
            base_pool(creds),
            proxy_route(
                Some(PolicyId(0)),
                Rewrite {
                    headers: HeaderPlan {
                        remove: &[],
                        set: hset,
                        origin: None,
                    },
                    ..Rewrite::IDENTITY
                },
            ),
        );

        // Missing file
        let empty_dir = TempCredDir::new("missing");
        assert!(PreparedRewrites::load_site(site, Some(&empty_dir.0)).is_err());

        // Non-UTF-8
        let bad_utf8 = TempCredDir::new("utf8");
        bad_utf8.write("upcred-0-0", b"\xff\xfeSECRET_DO_NOT_LEAK");
        let err = PreparedRewrites::load_site(site, Some(&bad_utf8.0))
            .unwrap_err()
            .to_string();
        assert!(!err.contains("SECRET_DO_NOT_LEAK"), "{err}");

        // Leading whitespace / control byte / >4096 bytes
        for (tag, payload) in [
            ("ows", b" SECRET_OWS_LEAK\n".to_vec()),
            ("ctrl", b"SECRET\x07CTRL\n".to_vec()),
            ("big", {
                let mut v = b"SECRET_BIG_".to_vec();
                v.resize(MAX_CREDENTIAL_BYTES + 2, b'x');
                v
            }),
        ] {
            let dir = TempCredDir::new(tag);
            dir.write("upcred-0-0", &payload);
            let err = PreparedRewrites::load_site(site, Some(&dir.0))
                .unwrap_err()
                .to_string();
            assert!(!err.contains("SECRET"), "leaked secret in {tag}: {err}");
        }
    }

    #[test]
    fn prepared_rewrites_rejects_impossible_target_and_static_violations() {
        let dir = TempCredDir::new("cap");
        // Constant query suffix exceeding 16384 bytes fails at startup.
        let big_val: &'static str = Box::leak("x".repeat(MAX_TARGET_BYTES).into_boxed_str());
        let qset: &'static [QueryAssignment] = Box::leak(
            vec![QueryAssignment {
                key: "k",
                value: Value::Literal(big_val),
            }]
            .into_boxed_slice(),
        );
        let site = leak_site(
            base_pool(&[]),
            proxy_route(
                None,
                Rewrite {
                    query: QueryPlan::Edit {
                        selection: Selection::Only(""),
                        set: qset,
                        assigned_packed: "k",
                    },
                    ..Rewrite::IDENTITY
                },
            ),
        );
        assert!(PreparedRewrites::load_site(site, Some(&dir.0)).is_err());

        // Static policy & ownership checks: query credential on public route or without Selection::Only.
        let creds: &'static [PoolCredential] = Box::leak(
            vec![PoolCredential {
                name: "k",
                credential: "upcred-0-0",
            }]
            .into_boxed_slice(),
        );
        let cred_qset: &'static [QueryAssignment] = Box::leak(
            vec![QueryAssignment {
                key: "k",
                value: Value::Credential(CredentialId(0)),
            }]
            .into_boxed_slice(),
        );
        let public_q = leak_site(
            base_pool(creds),
            proxy_route(
                None,
                Rewrite {
                    query: QueryPlan::Edit {
                        selection: Selection::Only(""),
                        set: cred_qset,
                        assigned_packed: "k",
                    },
                    ..Rewrite::IDENTITY
                },
            ),
        );
        assert!(PreparedRewrites::load_site(public_q, Some(&dir.0)).is_err());

        let non_only_q = leak_site(
            base_pool(creds),
            proxy_route(
                Some(PolicyId(0)),
                Rewrite {
                    query: QueryPlan::Edit {
                        selection: Selection::All,
                        set: cred_qset,
                        assigned_packed: "k",
                    },
                    ..Rewrite::IDENTITY
                },
            ),
        );
        assert!(PreparedRewrites::load_site(non_only_q, Some(&dir.0)).is_err());
    }
}
