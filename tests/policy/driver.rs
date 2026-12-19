// Run twice. First emit the actual Rust dispatch, then execute it and export
// the compiler's other output for an independent comparison in Lean.
#[allow(dead_code, unused_imports)]
mod policy;
mod source;
use policy::input as policy_input;
#[allow(dead_code, unused_imports)]
mod model;
mod site;
#[cfg(compare)]
use policy::Compiled;
use policy::{Binding, Client};
include!("cases.rs");
#[cfg(compare)]
mod native;
#[cfg(compare)]
use native::allow;

fn main() {
    let clients: Vec<_> = site::SITE
        .providers
        .iter()
        .map(|p| Client {
            name: p.name,
            group: p.group,
            fields: p.claims,
            scopes: p.scopes,
        })
        .collect();
    let bindings: Vec<_> = site::SITE
        .policies
        .iter()
        .map(|p| Binding {
            name: p.name,
            provider: match p.backend {
                model::AuthBackend::Oidc { provider } => Some(provider.0),
                model::AuthBackend::Forward { .. } => None,
            },
        })
        .collect();
    #[cfg(not(compare))]
    print!(
        "{}",
        policy::generate(&clients, &bindings, site::POLICY_INPUTS).unwrap()
    );
    #[cfg(compare)]
    {
        let rows: Vec<Compiled> =
            policy::compile(&clients, &bindings, site::POLICY_INPUTS).unwrap();
        compare_cases(&rows);
        println!(
            r#"["gate-iap-tape",1,[{}]]"#,
            rows.iter().map(export).collect::<Vec<_>>().join(",")
        );
    }
}
#[cfg(compare)]
fn compare(row: &Compiled, sub: &str, slots: &[Vec<String>], want: bool) {
    use policy::Atom;
    let actual = row.tests.as_ref().is_none_or(|code| {
        policy::run(code, |atom| match atom {
            Atom::Subject(value) => sub == value,
            Atom::Member(index, value) => slots
                .get(index)
                .is_some_and(|xs| xs.iter().any(|v| v == value)),
        })
        .unwrap()
    });
    assert_eq!(actual, want, "tape {}", row.id);
    assert_eq!(
        allow(row.id, row.provider, sub, slots),
        want,
        "native {}",
        row.id
    );
}
#[cfg(compare)]
fn export(row: &Compiled) -> String {
    use policy::{Atom, Edge};
    fn edge(e: Edge) -> String {
        match e {
            Edge::Skip(i) => format!(r#"["skip",{i}]"#),
            Edge::Stop(b) => format!(r#"["stop",{b}]"#),
        }
    }
    // Control bytes are excluded by the policy validator.
    fn escape(s: &str) -> String {
        s.replace('\\', "\\\\").replace('"', "\\\"")
    }
    let condition = match &row.tests {
        None => r#"["login"]"#.to_owned(),
        Some(code) => {
            let tests = code
                .iter()
                .map(|t| {
                    let atom = match t.atom {
                        Atom::Subject(s) => format!(r#"["sub","{}"]"#, escape(s)),
                        Atom::Member(i, s) => format!(r#"["member",{i},"{}"]"#, escape(s)),
                    };
                    format!("[{atom},{},{}]", edge(t.yes), edge(t.no))
                })
                .collect::<Vec<_>>()
                .join(",");
            format!(r#"["require",[{tests}]]"#)
        }
    };
    format!("[{},{},{condition}]", row.id, row.provider)
}
