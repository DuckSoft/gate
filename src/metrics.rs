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

const BOUNDS: [u64; 16] = [
    1000, 5000, 10000, 25000, 50000, 100000, 250000, 500000, 1000000, 2500000, 5000000, 10000000,
    30000000, 60000000, 120000000, 300000000,
];
struct Histogram<const N: usize = 13> {
    bins: [AtomicU64; N],
    micros: AtomicU64,
}
impl<const N: usize> Default for Histogram<N> {
    fn default() -> Self {
        Self {
            bins: [const { AtomicU64::new(0) }; N],
            micros: AtomicU64::new(0),
        }
    }
}
impl<const N: usize> Histogram<N> {
    fn record(&self, d: Duration) {
        let us = d.as_micros() as u64;
        let bin = BOUNDS[..N - 1].partition_point(|&limit| limit < us);
        self.bins[bin].fetch_add(1, Relaxed);
        self.micros.fetch_add(us, Relaxed);
    }
}
type Counts<const N: usize> = [AtomicU64; N];
#[derive(Default)]
struct PoolStats {
    outcomes: Counts<5>,
    connect: Histogram,
    headers: Histogram<17>,
    checkouts: Counts<2>,
    timeouts: Counts<5>,
    pending: AtomicU64,
}
struct Registry {
    views: Vec<&'static View>,
    requests: Layout<Counts<6>>,
    latency: Layout<Histogram>,
    activity: Vec<Activity>,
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
        activity: cells(views.iter().any(|v| v.activity), SITE.listeners.len()),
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
struct Activity {
    requests: AtomicU64,
    tcp: AtomicU64,
    quic: AtomicU64,
}

// A guard follows the owner of a connection or request, including task aborts.
#[must_use]
pub(crate) struct Active<'a>(&'a AtomicU64);
impl<'a> Active<'a> {
    fn new(cell: &'a AtomicU64) -> Self {
        cell.fetch_add(1, Relaxed);
        Self(cell)
    }
}
impl Drop for Active<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Relaxed);
    }
}

pub enum Transport {
    Tcp,
    Quic,
}
pub fn connection(listener: usize, transport: Transport) -> Option<Active<'static>> {
    let row = registry()?.activity.get(listener)?;
    Some(Active::new(match transport {
        Transport::Tcp => &row.tcp,
        Transport::Quic => &row.quic,
    }))
}

#[derive(Default)]
pub struct Observation {
    listener: Option<usize>,
    start: Option<Instant>,
    active: Option<Active<'static>>,
    transfer: Option<Transfer<'static>>,
    pub outcome: Outcome,
}

enum Attempt {
    Resolving,
    Connecting(Instant),
    Waiting(Instant),
    Streaming,
    Failed,
}

// Retries replace the attempt but retain a single logical pool request.
struct Transfer<'a> {
    pool: &'a PoolStats,
    _active: Active<'a>,
    attempt: Attempt,
}

impl<'a> Transfer<'a> {
    fn new(pool: &'a PoolStats) -> Self {
        Self {
            pool,
            _active: Active::new(&pool.pending),
            attempt: Attempt::Resolving,
        }
    }
    fn checkout(&mut self, reused: bool, now: Instant) {
        let Attempt::Connecting(t) = self.attempt else {
            return;
        };
        if !reused {
            self.pool.connect.record(now.duration_since(t));
        }
        self.pool.checkouts[usize::from(reused)].fetch_add(1, Relaxed);
        self.attempt = Attempt::Waiting(now);
    }
    fn header(&mut self, status: u16) {
        if let Attempt::Waiting(t) = self.attempt {
            if status == 101 || status >= 200 {
                self.pool.headers.record(t.elapsed());
                self.attempt = Attempt::Streaming;
            }
        }
    }
    fn fail(&mut self, error: Option<&pingora::Error>) {
        use pingora::{ErrorSource, ErrorType::*};
        let phase = match std::mem::replace(&mut self.attempt, Attempt::Failed) {
            // Resolver deadlines are handled directly at tokio::time::timeout.
            Attempt::Resolving if error.is_none() => 0,
            Attempt::Connecting(t) => {
                self.pool.connect.record(t.elapsed());
                match error.map(|e| e.etype()) {
                    Some(ConnectTimedout) => 1,
                    Some(TLSHandshakeTimedout) => 2,
                    _ => return,
                }
            }
            Attempt::Waiting(_) | Attempt::Streaming => {
                match error
                    .filter(|e| e.esource == ErrorSource::Upstream)
                    .map(|e| e.etype())
                {
                    Some(ReadTimedout) => 3,
                    Some(WriteTimedout) => 4,
                    _ => return,
                }
            }
            _ => return,
        };
        self.pool.timeouts[phase].fetch_add(1, Relaxed);
    }
}
impl Observation {
    pub fn begin(&mut self, listener: usize) {
        if let Some(m) = registry() {
            self.listener = Some(listener);
            self.active = m.activity.get(listener).map(|a| Active::new(&a.requests));
            if !m.latency.cells.is_empty() {
                self.start = Some(Instant::now());
            }
        }
    }
    pub fn resolving(&mut self, pool: PoolId) {
        if let Some(p) = registry().and_then(|m| m.pools.get(pool.0)) {
            self.outcome = Outcome::Resolution;
            self.transfer
                .get_or_insert_with(|| Transfer::new(p))
                .attempt = Attempt::Resolving;
        }
    }
    pub fn connecting(&mut self) {
        if let Some(t) = self.transfer.as_mut() {
            t.attempt = Attempt::Connecting(Instant::now());
            self.outcome = Outcome::Connect;
        }
    }
    pub fn connected(&mut self, reused: bool) {
        if let Some(t) = self.transfer.as_mut() {
            t.checkout(reused, Instant::now());
            self.outcome = Outcome::Transport;
        }
    }
    pub fn header(&mut self, status: u16) {
        if let Some(t) = self.transfer.as_mut() {
            t.header(status);
            self.outcome = Outcome::Response;
        }
    }
    pub fn failed(&mut self, error: Option<&pingora::Error>) {
        if let Some(t) = self.transfer.as_mut() {
            t.fail(error);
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
        self.active = None;
        self.transfer = None;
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

#[cfg(test)]
mod tests {
    use super::*;
    use pingora::{Error, ErrorType::*};

    fn sum<const N: usize>(cells: &Counts<N>) -> u64 {
        cells.iter().map(|x| x.load(Relaxed)).sum()
    }

    #[test]
    fn one_guard_across_retries_and_one_final_header() {
        let pool = PoolStats::default();
        let mut transfer = Transfer::new(&pool);
        let now = Instant::now();
        transfer.attempt = Attempt::Connecting(now);
        let e = Error::new_up(ConnectTimedout);
        transfer.fail(Some(&e));
        transfer.fail(Some(&e));
        transfer.attempt = Attempt::Connecting(now);
        transfer.checkout(false, now);
        transfer.header(100);
        transfer.header(103);
        assert_eq!(sum(&pool.headers.bins), 0);
        transfer.header(503);
        transfer.header(200);
        assert_eq!(pool.pending.load(Relaxed), 1);
        assert_eq!(pool.timeouts[1].load(Relaxed), 1);
        assert_eq!(sum(&pool.connect.bins), 2);
        assert_eq!(pool.checkouts[0].load(Relaxed), 1);
        assert_eq!(sum(&pool.headers.bins), 1);
        drop(transfer);
        assert_eq!(pool.pending.load(Relaxed), 0);
        let mut reused = Transfer::new(&pool);
        reused.attempt = Attempt::Connecting(now);
        reused.checkout(true, now);
        reused.header(101);
        reused.header(204);
        assert_eq!(pool.checkouts[1].load(Relaxed), 1);
        assert_eq!(sum(&pool.headers.bins), 2);
        assert_eq!(sum(&pool.connect.bins), 2);
    }

    #[test]
    fn typed_deadlines_and_cancellation() {
        let pool = PoolStats::default();
        let now = Instant::now();
        Transfer::new(&pool).fail(None);
        for ty in [ConnectTimedout, TLSHandshakeTimedout, ConnectRefused] {
            let mut t = Transfer::new(&pool);
            t.attempt = Attempt::Connecting(now);
            t.fail(Some(&Error::new_up(ty)));
        }
        for e in [
            Error::new_up(ReadTimedout),
            Error::new_up(WriteTimedout),
            Error::new_down(ReadTimedout),
            Error::new_down(WriteTimedout),
            Error::new_up(HTTPStatus(504)),
        ] {
            let mut t = Transfer::new(&pool);
            t.attempt = Attempt::Waiting(now);
            t.fail(Some(&e));
        }
        let mut cancelled = Transfer::new(&pool);
        cancelled.attempt = Attempt::Waiting(now);
        drop(cancelled);
        assert_eq!(pool.pending.load(Relaxed), 0);
        assert_eq!(sum(&pool.headers.bins), 0);
        assert!(pool
            .timeouts
            .iter()
            .all(|counter| counter.load(Relaxed) == 1));
    }
}
