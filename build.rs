//! Compile the exact site that the target binary will use. A build dependency
//! keeps the compiler on the build host even for cross-compilation.
#[path = "src/fixture.rs"]
mod fixture;
#[allow(dead_code, unused_imports)]
#[path = "src/model.rs"]
mod model;
use gate_codegen::policy::input as policy_input;
use gate_codegen::selectors as selector_source;
#[path = "src/site.rs"]
mod site;

use gate_codegen::{policy, HostInput, Kind, Rule};
use model::{Action, ProxyPath, RouteMatch};
use std::{env, fs, path::PathBuf};

fn main() {
    for file in ["src/model.rs", "src/site.rs", "src/fixture.rs"] {
        println!("cargo:rerun-if-changed={file}");
    }
    validate_site(&site::SITE);
    validate_site(&fixture::SITE);
    generate(&site::SITE, "selectors.rs");
    generate(&fixture::SITE, "fixture_selectors.rs");
    policies(&site::SITE, site::POLICY_INPUTS, "policies.rs");
    policies(
        &fixture::SITE,
        fixture::POLICY_INPUTS,
        "fixture_policies.rs",
    );
}

fn validate_site(site: &model::Site) {
    for listener in site.listeners {
        for &(_, host) in listener.names {
            if host.0 >= site.hosts.len() {
                eprintln!(
                    "gate: listener {:?} references out-of-range host {}",
                    listener.name, host.0
                );
                std::process::exit(1);
            }
        }
    }
    for host in site.hosts {
        for &(_, provider) in host.callbacks {
            if provider.0 >= site.providers.len() {
                eprintln!(
                    "gate: host {:?} callback references out-of-range provider {}",
                    host.name, provider.0
                );
                std::process::exit(1);
            }
        }
        for route in host.routes {
            if let Some(policy) = route.policy {
                if policy.0 >= site.policies.len() {
                    eprintln!(
                        "gate: host {:?} route {:?} references out-of-range policy {}",
                        host.name, route.path, policy.0
                    );
                    std::process::exit(1);
                }
            }
            for &net in route.networks {
                if net.0 >= site.networks.len() {
                    eprintln!(
                        "gate: host {:?} route {:?} references out-of-range network {}",
                        host.name, route.path, net.0
                    );
                    std::process::exit(1);
                }
            }
            if let Action::Proxy { pool, rewrite } = &route.action {
                if pool.0 >= site.pools.len() {
                    eprintln!(
                        "gate: host {:?} route {:?} references out-of-range upstream pool {}",
                        host.name, route.path, pool.0
                    );
                    std::process::exit(1);
                }
                let creds = site.pools[pool.0].credentials;
                if let model::QueryPlan::Edit { selection, set, .. } = rewrite.query {
                    for assign in set {
                        if let model::Value::Credential(cid) = assign.value {
                            if cid.0 >= creds.len() {
                                eprintln!(
                                    "gate: host {:?} route {:?} query {:?} references out-of-range credential {}",
                                    host.name, route.path, assign.key, cid.0
                                );
                                std::process::exit(1);
                            }
                            if route.policy.is_none() {
                                eprintln!(
                                    "gate: host {:?} route {:?} query credential {:?} requires non-public access policy",
                                    host.name, route.path, assign.key
                                );
                                std::process::exit(1);
                            }
                            if !matches!(selection, model::Selection::Only(_)) {
                                eprintln!(
                                    "gate: host {:?} route {:?} query credential {:?} requires explicit query.pass",
                                    host.name, route.path, assign.key
                                );
                                std::process::exit(1);
                            }
                        }
                    }
                }
                for assign in rewrite.headers.set {
                    if let model::HeaderValueSpec::Credential { id, .. } = assign.value {
                        if id.0 >= creds.len() {
                            eprintln!(
                                "gate: host {:?} route {:?} header {:?} references out-of-range credential {}",
                                host.name, route.path, assign.name, id.0
                            );
                            std::process::exit(1);
                        }
                        if route.policy.is_none() {
                            eprintln!(
                                "gate: host {:?} route {:?} header credential {:?} requires non-public access policy",
                                host.name, route.path, assign.name
                            );
                            std::process::exit(1);
                        }
                    }
                }
            }
        }
    }
    for policy in site.policies {
        if let model::AuthBackend::Oidc { provider } = policy.backend {
            if provider.0 >= site.providers.len() {
                eprintln!(
                    "gate: policy {:?} references out-of-range provider {}",
                    policy.name, provider.0
                );
                std::process::exit(1);
            }
        }
    }
}

fn policies(site: &model::Site, inputs: &[policy_input::NativeV1], file: &str) {
    let clients = site
        .providers
        .iter()
        .map(|p| policy::Client {
            group: p.group,
            name: p.name,
            fields: p.claims,
            scopes: p.scopes,
        })
        .collect::<Vec<_>>();
    let bindings = site
        .policies
        .iter()
        .map(|p| policy::Binding {
            name: p.name,
            provider: match p.backend {
                model::AuthBackend::Oidc { provider } => Some(provider.0),
                model::AuthBackend::Forward { .. } => None,
            },
        })
        .collect::<Vec<_>>();
    let source = policy::generate(&clients, &bindings, inputs).unwrap_or_else(|e| {
        eprintln!("gate: {e}");
        std::process::exit(1)
    });
    let path = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join(file);
    fs::write(&path, source).unwrap();
}

fn generate(site: &model::Site, filename: &str) {
    let mut source = String::new();
    let mut selectors = String::new();
    selector_source::stream(
        site.hosts,
        &mut source,
        &mut selectors,
        |_i, host| {
            let routes: Vec<_> = host
                .routes
                .iter()
                .map(|r| Rule {
                    kind: match r.matcher {
                        RouteMatch::Exact => Kind::Exact,
                        RouteMatch::Prefix => Kind::Prefix,
                        RouteMatch::Regex => Kind::Regex,
                    },
                    path: r.path,
                    exclude: r.exclude,
                    template: match &r.action {
                        Action::File(file) => Some(file.relative),
                        Action::Redirect { target, .. } => Some(*target),
                        Action::Proxy {
                            rewrite:
                                model::Rewrite {
                                    path: ProxyPath::Rewrite(t),
                                    ..
                                },
                            ..
                        } => Some(*t),
                        _ => None,
                    },
                })
                .collect();
            let input = HostInput {
                routes: &routes,
                table_prefixes: host.table_prefixes,
            };
            // Every host gets a compiled selector. There is no runtime fallback:
            // a host that can't compile fails the build with an explanation.
            match gate_codegen::compile_host(input) {
                Ok(compiled) => {
                    let plans = compiled.render_plans();
                    (compiled.tagged, compiled.body, plans)
                }
                Err(e) => {
                    eprintln!("{}", gate_codegen::explain(host.name, input, &e));
                    std::process::exit(1);
                }
            }
        },
        |_, _, _| {},
    );
    selector_source::finish(&mut source, &selectors);
    let path = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join(filename);
    fs::write(&path, source).unwrap();
}
