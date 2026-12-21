// The generated site owns the indexes. Only parsed values such as HTTP
// headers and IP networks need runtime storage.
mod bounds;
mod captures;
mod path;
#[cfg(test)]
use crate::model::RouteMatch;
use crate::model::{
    Action, AuthBackend, Host, HostId, Listener, Provider, Route, RouteId, Site, Text,
};
use anyhow::{ensure, Context, Result};
pub(crate) use captures::Captures;
use captures::Selector;
#[allow(unused_imports)] // Used by generated selectors when the site has templates.
use captures::{Piece, Spans};
use http::HeaderValue;
pub(crate) use path::{canon, CanonicalPath};
#[cfg(test)]
use regex::Regex;
use std::net::IpAddr;

use crate::site::SITE;
include!(concat!(env!("OUT_DIR"), "/selectors.rs"));
const _: () = assert!(SITE.hosts.len() == SELECTORS.len());

/// Describe how a host's selector was compiled: `native`, or `table` with
/// the subtrees that continue in a transition table.
pub fn backend(i: usize) -> String {
    let mut prefixes = crate::site::SITE.hosts[i].table_prefixes.to_vec();
    if prefixes.is_empty() {
        return "native".to_owned();
    }
    prefixes.sort_unstable();
    prefixes.dedup();
    format!("table {}", prefixes.join(" "))
}

#[derive(Clone)]
pub struct BoundHost {
    pub name: Text,
    pub id: HostId,
    pub host: &'static Host,
    pub public_port: u16,
    pub alt_svc: Option<HeaderValue>,
}

pub struct ListenerHosts {
    names: &'static [(Text, HostId)],
    resolved: Box<[BoundHost]>,
}

impl ListenerHosts {
    pub fn new(listener: &Listener, hosts: &'static [Host]) -> Result<Self> {
        let names = listener.names;
        ensure!(
            names.windows(2).all(|w| w[0].0 < w[1].0),
            "unsorted or duplicate names on {}",
            listener.name
        );
        let mut resolved = Vec::with_capacity(names.len());
        for &(name, id) in names {
            let host = &hosts[id.0];
            let port = url::Url::parse(host.origin)
                .with_context(|| format!("invalid public origin for {}", host.name))?
                .port_or_known_default()
                .context("missing public origin port")?;
            let alt_svc = if listener.http3 {
                Some(HeaderValue::from_str(&format!("h3=\":{port}\"; ma=86400"))?)
            } else {
                None
            };
            resolved.push(BoundHost {
                name,
                id,
                host,
                public_port: port,
                alt_svc,
            });
        }
        Ok(Self {
            names,
            resolved: resolved.into_boxed_slice(),
        })
    }

    pub fn find(&self, name: &str) -> Option<&BoundHost> {
        let lower;
        let key = if name.bytes().any(|b| b.is_ascii_uppercase()) {
            lower = name.to_ascii_lowercase();
            lower.as_str()
        } else {
            name
        };
        let i = self
            .names
            .binary_search_by_key(&key, |&(name, _)| name)
            .ok()?;
        Some(&self.resolved[i])
    }
}

pub struct Routing {
    pub hosts: Box<[RouteTable]>,
    networks: Box<[ipnet::IpNet]>,
}

impl Routing {
    pub fn new() -> Result<Self> {
        let site = &crate::site::SITE;
        let networks = site
            .networks
            .iter()
            .map(|s| {
                s.parse()
                    .with_context(|| format!("invalid client network {s}"))
            })
            .collect::<Result<_>>()?;
        let hosts = site
            .hosts
            .iter()
            .zip(SELECTORS.iter().copied())
            .map(|(host, select)| {
                RouteTable::new(site, host, select)
                    .with_context(|| format!("routes for {}", host.name))
            })
            .collect::<Result<_>>()?;
        Ok(Self { hosts, networks })
    }

    pub fn allowed(&self, r: &Route, ip: Option<IpAddr>) -> bool {
        r.networks.is_empty()
            || ip.is_some_and(|a| r.networks.iter().any(|n| self.networks[n.0].contains(&a)))
    }
}

fn validate_headers(site: &Site, host: &str, r: &Route) -> Result<()> {
    for &(key, val) in r.res_headers {
        let k = http::HeaderName::from_bytes(key.as_bytes())?;
        http::HeaderValue::from_str(val)?;
        ensure!(
            !matches!(
                k.as_str(),
                "content-length"
                    | "transfer-encoding"
                    | "connection"
                    | "upgrade"
                    | "set-cookie"
                    | "cookie"
            ) && !k.as_str().starts_with("x-gate-"),
            "reserved header {key}"
        );
    }
    if let Action::Proxy { pool, rewrite } = &r.action {
        crate::proxy::prepared::validate_static_rewrite(site, host, r, *pool, rewrite)?;
    }
    Ok(())
}

pub struct RouteTable {
    pub login_provider: Option<&'static Provider>,
    route_count: usize,
    selector: Selector,
}

impl RouteTable {
    fn new(site: &'static Site, host: &'static Host, selector: Selector) -> Result<Self> {
        let mut login_provider = None;
        for route in host.routes {
            validate_headers(site, host.name, route)
                .with_context(|| format!("headers for {}", route.path))?;
            if let Action::Redirect { origin, .. } = route.action {
                if !origin.is_empty() {
                    let url = url::Url::parse(origin).context("invalid redirect origin")?;
                    ensure!(
                        matches!(url.scheme(), "http" | "https")
                            && url.has_host()
                            && url.username().is_empty()
                            && url.password().is_none()
                            && url.path() == "/"
                            && url.query().is_none()
                            && url.fragment().is_none(),
                        "expected a fixed HTTP(S) redirect origin"
                    );
                }
            }
            if let Some(id) = route.policy {
                if let AuthBackend::Oidc { provider } = site.policies[id.0].backend {
                    login_provider = Some(&site.providers[provider.0]);
                }
            }
        }
        ensure!(
            selector.plans.is_empty() || selector.plans.len() == host.routes.len(),
            "compiled template count does not match site"
        );
        Ok(Self {
            login_provider,
            route_count: host.routes.len(),
            selector,
        })
    }

    pub fn select<'p>(&self, path: &'p CanonicalPath) -> Result<Option<(RouteId, Captures<'p>)>> {
        let Some((id, spans)) = (self.selector.run)(path.as_bytes()) else {
            return Ok(None);
        };
        ensure!(
            bounds::check_route_id(id.0, self.route_count),
            "selected route out of range in compiled selector"
        );
        let plan = self.selector.plans.get(id.0 as usize).copied().flatten();
        Ok(Some((id, Captures::new(path, plan, spans)?)))
    }
}

#[cfg(test)]
use gate_codegen::encode;

// A deliberately simple linear oracle for Gate's selection rule. Selection is
// independent of the route compiler: an exact location wins, then the first
// matching pattern in declaration order, then the longest segment prefix.
// Rules whose excludePrefix matches the path are skipped.
#[cfg(test)]
fn reference(host: &Host, path: &str) -> Option<RouteId> {
    let mut prefix: Option<(usize, usize)> = None;
    let mut pattern = None;
    for (i, r) in host.routes.iter().enumerate() {
        if r.exclude
            .iter()
            .any(|s| path.starts_with(encode(s).as_ref()))
        {
            continue;
        }
        let literal = encode(r.path);
        match r.matcher {
            RouteMatch::Exact if path == literal => return Some(RouteId(i as u32)),
            RouteMatch::Regex
                if pattern.is_none() && Regex::new(r.path).unwrap().is_match(path) =>
            {
                pattern = Some(i)
            }
            RouteMatch::Prefix
                if path.strip_prefix(&*literal).is_some_and(|rest| {
                    rest.is_empty() || rest.starts_with('/') || literal.ends_with('/')
                }) && prefix.is_none_or(|(n, _)| n < literal.len()) =>
            {
                prefix = Some((literal.len(), i))
            }
            _ => (),
        }
    }
    pattern
        .or(prefix.map(|(_, i)| i))
        .map(|i| RouteId(i as u32))
}

// Configured Nix packages run this Cargo test in their build sandbox. It only
// examines compiled data, so deployment certificates and secrets can stay offline.
#[cfg(test)]
#[test]
fn configured_routing_tables_compile() -> Result<()> {
    if SITE.hosts.is_empty() {
        return fixture::check();
    }
    check_site(&SITE, &SELECTORS)
}

#[cfg(test)]
fn check_site(site: &'static Site, selectors: &[Selector]) -> Result<()> {
    assert!(!site.hosts.is_empty());
    assert_eq!(site.hosts.len(), selectors.len());
    for listener in site.listeners {
        ListenerHosts::new(listener, site.hosts)?;
    }
    for (host, &selector) in site.hosts.iter().zip(selectors) {
        let table = RouteTable::new(site, host, selector)?;
        let literals = host
            .routes
            .iter()
            .filter(|r| r.matcher != RouteMatch::Regex)
            .map(|r| r.path);
        let excluded = host.routes.iter().flat_map(|r| r.exclude.iter().copied());
        for prefix in literals
            .chain(excluded)
            .chain(host.table_prefixes.iter().copied())
            .chain(["/"])
        {
            for suffix in ["", "/", "i", "/item", "-x", "%C3%A9"] {
                let path = format!("{}{suffix}", encode(prefix));
                let input = CanonicalPath::checked(&path);
                let selected = table.select(&input)?;
                assert_eq!(
                    selected.as_ref().map(|(id, _)| *id),
                    reference(host, &path),
                    "host {} path {path:?}",
                    host.name
                );
                if let Some((id, captures)) = selected {
                    let route = host.route(id);
                    let template = match &route.action {
                        Action::File(f) => f.relative,
                        Action::Redirect { target, .. } => target,
                        Action::Proxy {
                            rewrite:
                                crate::model::Rewrite {
                                    path: crate::model::ProxyPath::Rewrite(t),
                                    ..
                                },
                            ..
                        } => t,
                        _ => continue,
                    };
                    let mut expected = String::new();
                    if route.matcher == RouteMatch::Regex {
                        Regex::new(route.path)?
                            .captures(&path)
                            .unwrap()
                            .expand(template, &mut expected);
                    } else {
                        expected.push_str(template);
                    }
                    assert_eq!(
                        captures.expand(template),
                        expected.replace("{path}", &path),
                        "host {} template {template:?} path {path:?}",
                        host.name
                    );
                }
            }
        }
    }
    for policy in site.policies {
        if let AuthBackend::Forward { check, .. } = policy.backend {
            crate::routes::check_url(check)
                .with_context(|| format!("forward-auth policy {}", policy.name))?;
        }
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod fixture {
    use super::{
        check_site, CanonicalPath, ListenerHosts, Piece, Result, RouteId, RouteTable, Selector,
        Spans,
    };
    include!("fixture.rs");
    include!(concat!(env!("OUT_DIR"), "/fixture_selectors.rs"));
    const _: () = assert!(SITE.hosts.len() == SELECTORS.len());

    pub(super) fn check() -> Result<()> {
        check_site(&SITE, &SELECTORS)
    }

    #[test]
    fn listener_and_compiled_route_precedence() -> Result<()> {
        let hosts = ListenerHosts::new(&SITE.listeners[0], SITE.hosts)?;
        assert_eq!(hosts.find("FIXTURE.TEST").unwrap().public_port, 8080);
        assert!(hosts.find("other.test").is_none());
        let table = RouteTable::new(&SITE, &SITE.hosts[0], SELECTORS[0])?;
        for (path, expected) in [
            ("/api/42", 2),
            ("/api/123", 3),
            ("/api/raw/x", 0),
            ("/api/items", 1),
            ("/apis", 0),
            ("/caf%C3%A9/menu", 4),
        ] {
            assert_eq!(
                table.select(&CanonicalPath::checked(path))?.unwrap().0,
                RouteId(expected),
                "{path}"
            );
        }
        let input = CanonicalPath::checked("/api/123");
        let (_, captures) = table.select(&input)?.unwrap();
        assert_eq!(captures.get(0), Some("123"));
        assert_eq!(captures.expand("/items/$1"), "/items/123");
        Ok(())
    }
}
