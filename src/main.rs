mod auth;
mod device;
mod ingress;
mod metrics;
// The serving binary needs the same field types, without the host compiler.
#[cfg(not(test))]
#[allow(dead_code)]
#[path = "../gate-codegen/src/policy/input.rs"]
mod policy_input;
#[cfg(test)]
use gate_codegen::policy::input as policy_input;
mod model;
mod plain;
mod policy;
mod proxy;
mod quic;
mod ready;
mod routes;
mod routing;
mod site;
mod tls;
use anyhow::{ensure, Result};
use model::{Action, RouteMatch};
use pingora::server::{configuration::ServerConf, Server};
use site::SITE;

const MAX_HEADER_BYTES: usize = 32 * 1024;
const CLAMPED_LOG_PREFIXES: &[&str] = &["pingora", "h3", "quinn", "reqwest"];

fn is_clamped_log_target(target: &str) -> bool {
    CLAMPED_LOG_PREFIXES.iter().any(|prefix| {
        target == *prefix
            || target
                .strip_prefix(prefix)
                .is_some_and(|rest| rest.starts_with("::") || rest.starts_with('_'))
    })
}

/// Wraps `env_logger::Logger` so third-party HTTP/QUIC crates cannot emit
/// `info`/`debug`/`trace` logs containing raw upstream URIs or query
/// credentials even when `RUST_LOG=trace` or a submodule directive is set.
struct ClampedLogger(env_logger::Logger);

impl log::Log for ClampedLogger {
    fn enabled(&self, metadata: &log::Metadata<'_>) -> bool {
        if is_clamped_log_target(metadata.target()) && metadata.level() > log::Level::Warn {
            return false;
        }
        self.0.enabled(metadata)
    }

    fn log(&self, record: &log::Record<'_>) {
        if self.enabled(record.metadata()) {
            self.0.log(record);
        }
    }

    fn flush(&self) {
        self.0.flush();
    }
}

fn build_logger(spec: Option<&str>) -> ClampedLogger {
    let mut builder = env_logger::Builder::new();
    builder.filter_level(log::LevelFilter::Info);
    if let Some(spec) = spec {
        builder.parse_filters(spec);
    }
    ClampedLogger(builder.build())
}

fn init_logging() {
    let spec = std::env::var("RUST_LOG").ok();
    let logger = build_logger(spec.as_deref());
    let max_level = logger.0.filter();
    if log::set_boxed_logger(Box::new(logger)).is_ok() {
        log::set_max_level(max_level);
    }
}

fn main() -> Result<()> {
    init_logging();
    match std::env::args().nth(1).as_deref().unwrap_or("serve") {
        "describe" => {
            use sha2::{Digest, Sha256};
            println!(
                "site sha256 {:x}",
                Sha256::digest(include_bytes!("site.rs"))
            );
            for l in SITE.listeners {
                println!("listener {} {:?} {:?}", l.name, l.binds, l.scope);
            }
            for (i, h) in SITE.hosts.iter().enumerate() {
                println!("host {} {}", h.name, h.origin);
                println!("  routing {}", routing::backend(i));
                for r in h.routes {
                    let action = match &r.action {
                        Action::Proxy { pool, .. } => format!("proxy {}", SITE.pools[pool.0].name),
                        Action::Redirect {
                            status,
                            origin,
                            target,
                        } => {
                            format!("redirect {status} {origin}{target}")
                        }
                        Action::Metrics(_) => "metrics".into(),
                        Action::File(file) => format!("file {}", file.root),
                        Action::Return(status) => format!("return {status}"),
                    };
                    let matcher = match r.matcher {
                        RouteMatch::Regex => "regex",
                        RouteMatch::Exact => "exact",
                        RouteMatch::Prefix => "prefix",
                    };
                    let policy = r.policy.map_or("public", |id| SITE.policies[id.0].name);
                    println!("  {matcher} {} -> {action} [{policy}]", r.path);
                }
            }
            return Ok(());
        }
        "status" => return tls::command(b'S'),
        "reload-certificates" => return tls::command(b'R'),
        "serve" => (),
        _ => anyhow::bail!("expected serve, describe, status or reload-certificates"),
    }
    ensure!(
        !SITE.listeners.is_empty(),
        "build a configured Gate with the NixOS module"
    );
    // Install before Pingora or any outbound client initializes rustls.
    tls::install_provider()?;
    let conf = ServerConf {
        max_retries: 4, // total connection attempts across resolved addresses
        threads: std::thread::available_parallelism()?.get().min(16),
        grace_period_seconds: Some(5),
        graceful_shutdown_timeout_seconds: Some(30),
        ..Default::default()
    };
    let mut srv = Server::new_with_opt_and_conf(None, conf);
    srv.bootstrap();
    srv.add_service(ingress::Ingress::new(&srv.configuration)?);
    ready::notify()?;
    srv.run_forever()
}

#[cfg(test)]
mod tests {
    use super::*;
    use log::{Level, Log, Metadata};

    #[test]
    fn clamped_logger_caps_third_party_http_and_quic_crates_to_warn() {
        let logger = build_logger(Some(
            "trace,pingora_proxy::proxy_h1=trace,h3::server=debug,quinn_proto::connection=trace,reqwest::connect=info",
        ));
        for target in [
            "pingora",
            "pingora_proxy::proxy_h1",
            "h3",
            "h3::server",
            "quinn",
            "quinn_proto::connection",
            "reqwest",
            "reqwest::connect",
        ] {
            for blocked in [Level::Info, Level::Debug, Level::Trace] {
                let meta = Metadata::builder().level(blocked).target(target).build();
                assert!(
                    !logger.enabled(&meta),
                    "expected {target} at {blocked} to be clamped"
                );
            }
            for allowed in [Level::Warn, Level::Error] {
                let meta = Metadata::builder().level(allowed).target(target).build();
                assert!(
                    logger.enabled(&meta),
                    "expected {target} at {allowed} to remain enabled"
                );
            }
        }
        // Gate's own targets remain unaffected by the third-party clamp.
        let gate_trace = Metadata::builder()
            .level(Level::Trace)
            .target("gate::proxy")
            .build();
        assert!(logger.enabled(&gate_trace));
    }
}
