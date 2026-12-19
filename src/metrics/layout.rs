//! Build dense recording slots and their inverse scrape projections once.
//! No lookup by label or iteration over views on the request path.
use super::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Key {
    listener: Option<usize>,
    host: Option<usize>,
    route: Option<usize>,
}

impl Key {
    fn at(self, level: Level) -> Self {
        Self {
            listener: self.listener.filter(|_| level >= Level::Listener),
            host: self.host.filter(|_| level >= Level::Host),
            route: self.route.filter(|_| level >= Level::Route),
        }
    }

    fn labels(self, level: Level) -> String {
        let mut labels = Vec::new();
        if level >= Level::Listener {
            labels.push(label(
                "listener",
                SITE.listeners[self.listener.unwrap()].name,
            ));
        }
        if level >= Level::Host {
            labels.push(label("host", self.host.map_or("-", |h| SITE.hosts[h].name)));
        }
        if level == Level::Route {
            let route = match (self.host, self.route) {
                (Some(h), Some(r)) => {
                    let rule = &SITE.hosts[h].routes[r];
                    match rule.matcher {
                        RouteMatch::Exact => format!("exact:{}", rule.path),
                        RouteMatch::Prefix => format!("prefix:{}", rule.path),
                        RouteMatch::Regex => format!("pattern:{r}"),
                    }
                }
                _ => "-".into(),
            };
            labels.push(label("route", &route));
        }
        labels.join(",")
    }
}

pub(super) type Projection = Vec<(String, Vec<usize>)>;
pub(super) struct Layout<T> {
    pub cells: Vec<T>,
    // Per listener, then host. The final host slot is for unmatched requests.
    bindings: Vec<Vec<Option<(usize, bool)>>>,
    pub views: Vec<Projection>,
}

impl<T: Default> Layout<T> {
    pub fn new(views: &[&View], level: fn(&View) -> Level) -> Self {
        let mut keys = BTreeMap::new();
        let mut bindings = vec![];
        if views.iter().any(|v| level(v) != Level::Off) {
            for (l, listener) in SITE.listeners.iter().enumerate() {
                let mut hosts = vec![None; SITE.hosts.len() + 1];
                let ids: BTreeSet<_> = listener.names.iter().map(|(_, h)| h.0).collect();
                for host in ids.into_iter().map(Some).chain([None]) {
                    let detail = views
                        .iter()
                        .filter(|v| v.accepts(host) && level(v) != Level::Off)
                        .map(|v| {
                            if v.hosts.is_empty() {
                                level(v)
                            } else {
                                level(v).max(Level::Host)
                            }
                        })
                        .max();
                    let Some(detail) = detail else { continue };
                    let key = Key {
                        listener: Some(l),
                        host,
                        route: None,
                    }
                    .at(detail);
                    let next = keys.len();
                    let base = *keys.entry(key).or_insert(next);
                    hosts[host.unwrap_or(SITE.hosts.len())] = Some((base, detail == Level::Route));
                    if let Some(h) = host.filter(|_| detail == Level::Route) {
                        for r in 0..SITE.hosts[h].routes.len() {
                            keys.insert(
                                Key {
                                    route: Some(r),
                                    ..key
                                },
                                base + r + 1,
                            );
                        }
                    }
                }
                bindings.push(hosts);
            }
        }
        let projections = views
            .iter()
            .map(|v| {
                let mut groups = BTreeMap::<Key, Vec<usize>>::new();
                if level(v) != Level::Off {
                    for (&key, &id) in &keys {
                        if v.accepts(key.host) {
                            groups.entry(key.at(level(v))).or_default().push(id);
                        }
                    }
                }
                groups
                    .into_iter()
                    .map(|(k, ids)| (k.labels(level(v)), ids))
                    .collect()
            })
            .collect();
        Self {
            cells: std::iter::repeat_with(T::default)
                .take(keys.len())
                .collect(),
            bindings,
            views: projections,
        }
    }

    pub fn get(&self, l: usize, h: Option<HostId>, r: Option<RouteId>) -> Option<&T> {
        let (base, per_route) = self.bindings.get(l)?[h.map_or(SITE.hosts.len(), |h| h.0)]?;
        let offset = if per_route {
            r.map_or(0, |id| id.0 as usize + 1)
        } else {
            0
        };
        Some(&self.cells[base + offset])
    }
}
