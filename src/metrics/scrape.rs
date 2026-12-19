use super::*;
use pingora::{http::ResponseHeader, proxy::Session, Result};
use std::fmt::Write;
use tokio::sync::Semaphore;

static SCRAPES: Semaphore = Semaphore::const_new(2);
pub(super) fn label(name: &str, value: &str) -> String {
    let value = value
        .replace('\\', "\\\\")
        .replace('"', "\\\"")
        .replace('\n', "\\n");
    format!("{name}=\"{value}\"")
}
fn sample(out: &mut String, name: &str, labels: &str, extra: &str, value: impl std::fmt::Display) {
    if labels.is_empty() && extra.is_empty() {
        writeln!(out, "{name} {value}").unwrap();
        return;
    }
    let comma = if labels.is_empty() || extra.is_empty() {
        ""
    } else {
        ","
    };
    writeln!(out, "{name}{{{labels}{comma}{extra}}} {value}").unwrap();
}
fn family(out: &mut String, name: &str, kind: &str, help: &str) {
    writeln!(out, "# HELP {name} {help}\n# TYPE {name} {kind}").unwrap();
}
fn counters<const N: usize>(
    out: &mut String,
    name: &str,
    labels: &str,
    row: &Counts<N>,
    dimension: &str,
    values: [&str; N],
) {
    for (cell, value) in row.iter().zip(values) {
        sample(
            out,
            name,
            labels,
            &label(dimension, value),
            cell.load(Relaxed),
        );
    }
}
fn histogram<'a, const N: usize>(
    out: &mut String,
    name: &str,
    labels: &str,
    items: impl Iterator<Item = &'a Histogram<N>>,
) {
    let mut bins = [0u128; N];
    let mut sum = 0u128;
    for h in items {
        for (dst, src) in bins.iter_mut().zip(&h.bins) {
            *dst += src.load(Relaxed) as u128;
        }
        sum += h.micros.load(Relaxed) as u128;
    }
    let mut n = 0;
    for (i, bin) in bins.into_iter().enumerate() {
        n += bin;
        let bound = BOUNDS[..N - 1]
            .get(i)
            .map_or_else(|| "+Inf".to_owned(), |us| (*us as f64 / 1e6).to_string());
        sample(
            out,
            &format!("{name}_bucket"),
            labels,
            &label("le", &bound),
            n,
        );
    }
    sample(out, &format!("{name}_sum"), labels, "", sum as f64 / 1e6);
    sample(out, &format!("{name}_count"), labels, "", n);
}
async fn flush(s: &mut Session, out: &mut String, end: bool) -> Result<()> {
    if end || out.len() >= 16384 {
        s.write_response_body(Some(std::mem::take(out).into()), end)
            .await?;
    }
    Ok(())
}
pub async fn serve(s: &mut Session, v: &View, headers: &[(Text, Text)]) -> Result<bool> {
    if !matches!(s.req_header().method.as_str(), "GET" | "HEAD") {
        return crate::proxy::reply(s, 405, &[("allow", "GET, HEAD")], "").await;
    }
    let Ok(_permit) = SCRAPES.try_acquire() else {
        return crate::proxy::reply(s, 503, &[("retry-after", "1")], "").await;
    };
    let m = REGISTRY.get().expect("metrics initialized");
    let id = m.views.iter().position(|x| *x == v).unwrap();
    let mut h = ResponseHeader::build(200, None)?;
    for &(k, val) in headers {
        h.insert_header(k, val)?;
    }
    h.insert_header("content-type", "text/plain; version=0.0.4; charset=utf-8")?;
    h.insert_header("cache-control", "no-store")?;
    crate::proxy::advertise(s, &mut h)?;
    let head = s.req_header().method == "HEAD";
    s.write_response_header(Box::new(h), head).await?;
    if head {
        return Ok(true);
    }
    let mut buf = String::new();
    let out = &mut buf;
    if v.requests != Level::Off {
        let name = "gate_requests_total";
        family(
            out,
            name,
            "counter",
            "Completed HTTP requests by written status class.",
        );
        for (labels, ids) in &m.requests.views[id] {
            for (i, class) in ["none", "1xx", "2xx", "3xx", "4xx", "5xx"]
                .iter()
                .enumerate()
            {
                let n: u128 = ids
                    .iter()
                    .map(|&idx| m.requests.cells[idx][i].load(Relaxed) as u128)
                    .sum();
                sample(out, name, labels, &label("status_class", class), n);
            }
            flush(s, out, false).await?;
        }
    }
    if v.latency != Level::Off {
        let name = "gate_request_duration_seconds";
        family(
            out,
            name,
            "histogram",
            "HTTP request lifetime through completion.",
        );
        for (labels, ids) in &m.latency.views[id] {
            histogram(
                out,
                name,
                labels,
                ids.iter().map(|&idx| &m.latency.cells[idx]),
            );
            flush(s, out, false).await?;
        }
    }
    if v.activity {
        let name = "gate_requests_in_flight";
        family(
            out,
            name,
            "gauge",
            "Active request contexts including this scrape.",
        );
        for (a, l) in m.activity.iter().zip(SITE.listeners) {
            sample(
                out,
                name,
                &label("listener", l.name),
                "",
                a.requests.load(Relaxed),
            );
            flush(s, out, false).await?;
        }
        let name = "gate_downstream_connections_active";
        family(
            out,
            name,
            "gauge",
            "Application-owned transports including idle keep-alive.",
        );
        for (a, l) in m.activity.iter().zip(SITE.listeners) {
            let labels = label("listener", l.name);
            sample(out, name, &labels, "transport=\"tcp\"", a.tcp.load(Relaxed));
            if l.http3 {
                sample(
                    out,
                    name,
                    &labels,
                    "transport=\"quic\"",
                    a.quic.load(Relaxed),
                );
            }
            flush(s, out, false).await?;
        }
    }
    if v.upstreams {
        let name = "gate_upstream_requests_total";
        family(
            out,
            name,
            "counter",
            "Logical proxy requests including retries.",
        );
        for (stats, p) in m.pools.iter().zip(SITE.pools) {
            counters(
                out,
                name,
                &label("pool", p.name),
                &stats.outcomes,
                "outcome",
                [
                    "response",
                    "resolution_error",
                    "connect_error",
                    "transport_error",
                    "cancelled",
                ],
            );
            flush(s, out, false).await?;
        }
        let name = "gate_upstream_connect_duration_seconds";
        family(
            out,
            name,
            "histogram",
            "Fresh upstream connection attempts excluding DNS.",
        );
        for (stats, p) in m.pools.iter().zip(SITE.pools) {
            histogram(
                out,
                name,
                &label("pool", p.name),
                std::iter::once(&stats.connect),
            );
            flush(s, out, false).await?;
        }
        let name = "gate_upstream_requests_in_flight";
        family(
            out,
            name,
            "gauge",
            "Logical proxy requests from pool selection through completion.",
        );
        for (stats, p) in m.pools.iter().zip(SITE.pools) {
            sample(
                out,
                name,
                &label("pool", p.name),
                "",
                stats.pending.load(Relaxed),
            );
            flush(s, out, false).await?;
        }
        let name = "gate_upstream_checkouts_total";
        family(
            out,
            name,
            "counter",
            "Successful upstream connection checkouts.",
        );
        for (stats, p) in m.pools.iter().zip(SITE.pools) {
            counters(
                out,
                name,
                &label("pool", p.name),
                &stats.checkouts,
                "kind",
                ["fresh", "reused"],
            );
            flush(s, out, false).await?;
        }
        let name = "gate_upstream_timeouts_total";
        family(
            out,
            name,
            "counter",
            "Upstream attempts that reached a deadline.",
        );
        for (stats, p) in m.pools.iter().zip(SITE.pools) {
            counters(
                out,
                name,
                &label("pool", p.name),
                &stats.timeouts,
                "phase",
                ["resolve", "connect", "tls", "read", "write"],
            );
            flush(s, out, false).await?;
        }
        let name = "gate_upstream_response_header_duration_seconds";
        family(
            out,
            name,
            "histogram",
            "Time from upstream checkout through the first final response header.",
        );
        for (stats, p) in m.pools.iter().zip(SITE.pools) {
            histogram(
                out,
                name,
                &label("pool", p.name),
                std::iter::once(&stats.headers),
            );
            flush(s, out, false).await?;
        }
    }
    if v.authentication {
        let name = "gate_auth_decisions_total";
        family(out, name, "counter", "Access policy decisions.");
        for (row, p) in m.auth.iter().zip(SITE.policies) {
            counters(
                out,
                name,
                &label("policy", p.name),
                row,
                "outcome",
                ["allowed", "denied", "unauthenticated", "unavailable"],
            );
            flush(s, out, false).await?;
        }
        let name = "gate_oidc_renewals_total";
        family(out, name, "counter", "Session renewal operations.");
        for (row, p) in m.renewals.iter().zip(SITE.providers) {
            counters(
                out,
                name,
                &label("provider", p.name),
                row,
                "outcome",
                ["success", "rejected", "unavailable", "error"],
            );
            flush(s, out, false).await?;
        }
    }
    if v.certificates {
        let hosts = m.certs.expiries();
        for name in [
            "gate_tls_cert_loaded",
            "gate_tls_cert_expiry_timestamp_seconds",
        ] {
            family(
                out,
                name,
                "gauge",
                if name.ends_with("loaded") {
                    "Certificate loaded."
                } else {
                    "Earliest certificate expiry in the loaded chain."
                },
            );
            for (i, host) in SITE.hosts.iter().enumerate() {
                if host.certificate.is_none() || !v.accepts(Some(i)) {
                    continue;
                }
                let expiry = hosts.get(host.name);
                let labels = label("host", host.name);
                if name.ends_with("loaded") {
                    sample(out, name, &labels, "", u8::from(expiry.is_some()));
                } else if let Some(t) = expiry {
                    sample(out, name, &labels, "", t);
                }
                flush(s, out, false).await?;
            }
        }
    }
    if v.devices {
        let name = "gate_device_listener_state";
        family(out, name, "gauge", "Current state of a device binding.");
        for (l, d, active) in crate::device::snapshot() {
            let labels = format!("{},{}", label("listener", l), label("device", d));
            for state in ["waiting", "active", "failed"] {
                sample(
                    out,
                    name,
                    &labels,
                    &label("state", state),
                    u8::from(state == active),
                );
            }
            flush(s, out, false).await?;
        }
    }
    if v.http3 {
        for (i, name) in ["gate_http3_resets_total", "gate_http3_goaways_total"]
            .iter()
            .enumerate()
        {
            family(out, name, "counter", "Locally initiated HTTP/3 signals.");
            for (l, row) in SITE.listeners.iter().zip(&m.quic) {
                if l.http3 {
                    sample(
                        out,
                        name,
                        &label("listener", l.name),
                        "",
                        row[i].load(Relaxed),
                    );
                }
                flush(s, out, false).await?;
            }
        }
    }
    flush(s, out, true).await?;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn escaped_labels_and_concurrent_histograms() {
        assert_eq!(label("route", "a\"b\\c\nd"), r#"route="a\"b\\c\nd""#);
        let h: Histogram = Histogram::default();
        std::thread::scope(|s| {
            for _ in 0..4 {
                s.spawn(|| {
                    for _ in 0..1000 {
                        h.record(Duration::from_millis(5));
                    }
                });
            }
        });
        let mut text = String::new();
        histogram(&mut text, "latency", "", std::iter::once(&h));
        for line in [
            "latency_bucket{le=\"0.001\"} 0",
            "latency_bucket{le=\"0.005\"} 4000",
            "latency_bucket{le=\"+Inf\"} 4000",
            "latency_count 4000",
            "latency_sum 20",
        ] {
            assert!(text.lines().any(|s| s == line), "{text}");
        }
    }
}
