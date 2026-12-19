//! A site has one recorder. Each endpoint projects a subset of its measurements.
mod layout;
mod scrape;
use crate::{model::*, site::SITE, tls::Certificates};
use layout::Layout;
use std::{
    sync::{
        atomic::{AtomicU64, Ordering::Relaxed},
        Arc, OnceLock,
    },
    time::{Duration, Instant},
};

use scrape::label;
pub use scrape::serve;

impl View {
    fn accepts(&self, host: Option<usize>) -> bool {
        self.hosts.is_empty() || host.is_some_and(|id| self.hosts.contains(&HostId(id)))
    }
}

const BOUNDS: [u64; 12] = [
    1000, 5000, 10000, 25000, 50000, 100000, 250000, 500000, 1000000, 2500000, 5000000, 10000000,
];
#[derive(Default)]
struct Histogram {
    bins: [AtomicU64; BOUNDS.len() + 1],
    micros: AtomicU64,
}
impl Histogram {
    fn record(&self, d: Duration) {
        let us = d.as_micros() as u64;
        let bin = BOUNDS.partition_point(|&limit| limit < us);
        self.bins[bin].fetch_add(1, Relaxed);
        self.micros.fetch_add(us, Relaxed);
    }
}
type Counts<const N: usize> = [AtomicU64; N];
#[derive(Default)]
struct PoolStats {
    outcomes: Counts<5>,
    connect: Histogram,
}
struct Registry {
    views: Vec<&'static View>,
    requests: Layout<Counts<6>>,
    latency: Layout<Histogram>,
    pools: Vec<PoolStats>,
    auth: Vec<Counts<4>>,
    renewals: Vec<Counts<4>>,
    quic: Vec<Counts<2>>,
    certs: Arc<Certificates>,
}
static REGISTRY: OnceLock<Registry> = OnceLock::new();

// Fold the no-exporter case out of the generated binary.
pub const ENABLED: bool = {
    let mut enabled = false;
    let mut h = 0;
    while h < SITE.hosts.len() {
        let routes = SITE.hosts[h].routes;
        let mut r = 0;
        while r < routes.len() {
            if matches!(routes[r].action, Action::Metrics(_)) {
                enabled = true;
            }
            r += 1;
        }
        h += 1;
    }
    enabled
};
fn registry() -> Option<&'static Registry> {
    if ENABLED {
        REGISTRY.get()
    } else {
        None
    }
}
fn cells<T: Default>(enabled: bool, len: usize) -> Vec<T> {
    std::iter::repeat_with(T::default)
        .take(if enabled { len } else { 0 })
        .collect()
}
pub fn init(certs: &Arc<Certificates>) {
    if !ENABLED {
        return;
    }
    let views: Vec<_> = SITE
        .hosts
        .iter()
        .flat_map(|h| h.routes)
        .filter_map(|r| match &r.action {
            Action::Metrics(view) => Some(view),
            _ => None,
        })
        .collect();
    let auth = views.iter().any(|v| v.authentication);
    REGISTRY.get_or_init(|| Registry {
        requests: Layout::new(&views, |v| v.requests),
        latency: Layout::new(&views, |v| v.latency),
        auth: cells(auth, SITE.policies.len()),
        renewals: cells(auth, SITE.providers.len()),
        pools: cells(views.iter().any(|v| v.upstreams), SITE.pools.len()),
        quic: cells(views.iter().any(|v| v.http3), SITE.listeners.len()),
        certs: certs.clone(),
        views,
    });
}
pub fn listener_id(l: &Listener) -> usize {
    if !ENABLED {
        return 0;
    }
    SITE.listeners
        .iter()
        .position(|x| x.name == l.name)
        .expect("compiled listener")
}

#[derive(Default, Clone, Copy)]
pub enum Outcome {
    Response,
    Resolution,
    Connect,
    Transport,
    #[default]
    Cancelled,
}
pub enum Decision {
    Allowed,
    Denied,
    Unauthenticated,
    Unavailable,
}
pub enum Renewal {
    Success,
    Rejected,
    Unavailable,
    Error,
}
pub fn decision(id: PolicyId, result: Decision) {
    if let Some(row) = registry().and_then(|m| m.auth.get(id.0)) {
        row[result as usize].fetch_add(1, Relaxed);
    }
}
pub fn renewal(p: &Provider, result: Renewal) {
    if let Some(m) = registry().filter(|m| !m.renewals.is_empty()) {
        let i = SITE
            .providers
            .binary_search_by_key(&p.name, |x| x.name)
            .expect("compiled provider");
        m.renewals[i][result as usize].fetch_add(1, Relaxed);
    }
}
pub fn quic(l: usize, goaway: bool) {
    if let Some(row) = registry().and_then(|m| m.quic.get(l)) {
        row[usize::from(goaway)].fetch_add(1, Relaxed);
    }
}

#[derive(Default)]
pub struct Observation {
    listener: Option<usize>,
    start: Option<Instant>,
    connecting: Option<Instant>,
    pub outcome: Outcome,
}
impl Observation {
    pub fn begin(&mut self, listener: usize) {
        if let Some(m) = registry() {
            self.listener = Some(listener);
            if !m.latency.cells.is_empty() {
                self.start = Some(Instant::now());
            }
        }
    }
    pub fn connecting(&mut self) {
        if registry().is_some_and(|m| !m.pools.is_empty()) {
            self.connecting = Some(Instant::now());
            self.outcome = Outcome::Connect;
        }
    }
    pub fn connected(&mut self, pool: Option<PoolId>, reused: bool) {
        if let (Some(t), Some(id)) = (self.connecting.take(), pool) {
            if !reused {
                REGISTRY.get().unwrap().pools[id.0]
                    .connect
                    .record(t.elapsed());
            }
        }
    }
    pub fn finish(
        &mut self,
        h: Option<HostId>,
        r: Option<RouteId>,
        p: Option<PoolId>,
        status: u16,
    ) {
        let Some(l) = self.listener.take() else {
            return;
        };
        let m = REGISTRY.get().unwrap();
        if let Some(row) = m.requests.get(l, h, r) {
            row[usize::from(status / 100).min(5)].fetch_add(1, Relaxed);
        }
        if let Some(hist) = m.latency.get(l, h, r) {
            hist.record(self.start.unwrap().elapsed());
        }
        if let Some(pool) = p.and_then(|p| m.pools.get(p.0)) {
            pool.outcomes[self.outcome as usize].fetch_add(1, Relaxed);
        }
    }
}
