//! Compile the exact site that the target binary will use. A build dependency
//! keeps the compiler on the build host even for cross-compilation.
#[path = "src/fixture.rs"]
mod fixture;
#[allow(dead_code)]
#[path = "src/model.rs"]
mod model;
use gate_codegen::policy::input as policy_input;
#[path = "src/site.rs"]
mod site;

use gate_codegen::{policy, Kind, Piece, Rule};
use model::{Action, ProxyPath, RouteMatch};
use std::{env, fmt::Write, fs, path::PathBuf};

fn main() {
    for file in ["src/model.rs", "src/site.rs", "src/fixture.rs"] {
        println!("cargo:rerun-if-changed={file}");
    }
    println!("cargo:rerun-if-env-changed=GATE_TDFA_DIR");
    let dump = env::var_os("GATE_TDFA_DIR").map(PathBuf::from);
    generate(&site::SITE, "selectors.rs", dump.as_deref());
    generate(&fixture::SITE, "fixture_selectors.rs", None);
    let native = policies(&site::SITE, site::POLICY_INPUTS, "policies.rs");
    println!("cargo:rerun-if-env-changed=GATE_POLICY_REFERENCE");
    if let Some(reference) = env::var_os("GATE_POLICY_REFERENCE") {
        let expected = PathBuf::from(reference);
        println!("cargo:rerun-if-changed={}", expected.display());
        if fs::read(native).unwrap() != fs::read(expected).unwrap() {
            panic!("gate: generated policies.rs differs from the Lean reference");
        }
    }
    policies(
        &fixture::SITE,
        fixture::POLICY_INPUTS,
        "fixture_policies.rs",
    );
}

fn policies(site: &model::Site, inputs: &[policy_input::NativeV1], file: &str) -> PathBuf {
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
    let compiled = policy::compile(&clients, &bindings, inputs).unwrap_or_else(|e| {
        eprintln!("gate: {e}");
        std::process::exit(1)
    });
    let path = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join(file);
    fs::write(&path, policy::dispatch(&compiled)).unwrap();
    path
}

fn generate(site: &model::Site, filename: &str, dump: Option<&std::path::Path>) {
    let mut ranges = Vec::new();
    let mut source = String::new();
    let mut selectors = Vec::new();
    for (i, host) in site.hosts.iter().enumerate() {
        let rules: Vec<_> = host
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
            })
            .collect();
        let prefixes = host.table_prefixes;
        let templates = host
            .routes
            .iter()
            .map(|r| match &r.action {
                Action::File(file) => Some(file.relative),
                Action::Redirect { target, .. } => Some(*target),
                Action::Proxy {
                    path: ProxyPath::Rewrite(t),
                    ..
                } => Some(*t),
                _ => None,
            })
            .collect::<Vec<_>>();
        // Every host gets a compiled selector. There is no runtime fallback:
        // a host that can't compile fails the build with an explanation.
        let compiled = gate_codegen::compile_host_observed(&rules, &templates, prefixes, |raw| {
            if let Some(dir) = dump {
                let out = fs::File::create(dir.join(format!("{i}.json"))).unwrap();
                raw.write_json(std::io::BufWriter::new(out)).unwrap();
            }
        });
        match compiled {
            Ok(compiled) => {
                let body = if compiled.tagged {
                    compiled.body
                } else {
                    format!("fn plain(path:&[u8])->Option<RouteId>{{ {} }}\nplain(path).map(|id| (id,Spans::new(&[])))",compiled.body)
                };
                writeln!(
                    source,
                    "#[allow(unused_mut, unused_variables, unused_assignments, clippy::never_loop, clippy::question_mark)]\nfn host_{i}(path: &[u8]) -> Option<(RouteId,Spans)> {{"
                )
                .unwrap();
                let start = source.len();
                source.push_str(&body);
                if dump.is_some() {
                    ranges.push((compiled.tagged, start..source.len()));
                }
                source.push_str("}\n");
                let mut plans = String::new();
                if compiled.plans.iter().any(Option::is_some) {
                    for plan in compiled.plans {
                        if let Some(t) = plan {
                            plans.push_str("Some(&[");
                            for piece in t.pieces {
                                match piece {
                                    Piece::Text(s) => write!(plans, "Piece::Text({s:?}),"),
                                    Piece::Group(k) => write!(plans, "Piece::Group({k}),"),
                                }
                                .unwrap();
                            }
                            plans.push_str("]),");
                        } else {
                            plans.push_str("None,");
                        }
                    }
                }
                selectors.push(format!("Selector {{ run:host_{i}, plans:&[{plans}] }}"));
            }
            Err(e) => {
                eprintln!("{}", gate_codegen::explain(host.name, &rules, prefixes, &e));
                std::process::exit(1);
            }
        }
    }
    writeln!(
        source,
        "static SELECTORS: [Selector; SITE.hosts.len()] = [{}];",
        selectors.join(", ")
    )
    .unwrap();
    let path = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join(filename);
    fs::write(&path, source).unwrap();
    if let Some(dir) = dump {
        // Read back the bodies from the file included by the serving binary.
        let artifact = fs::read(path).unwrap();
        assert_eq!(ranges.len(), site.hosts.len());
        let mut manifest = String::new();
        for (i, (tagged, bytes)) in ranges.into_iter().enumerate() {
            if tagged {
                fs::write(dir.join(format!("{i}.rs")), &artifact[bytes]).unwrap();
                manifest.push_str("tagged\n");
            } else {
                manifest.push_str("plain\n");
            }
        }
        fs::write(dir.join("hosts"), manifest).unwrap();
    }
}
