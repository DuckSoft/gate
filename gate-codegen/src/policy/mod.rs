//! Host-side compiler for Gate's positive OIDC predicates.
//! Declarations are validated and resolved once into typed `ResolvedPolicy`
//! values, which feed both native Rust emission (`generate`) and the
//! diagnostic short-circuit tape (`compile`).
mod emitter;
pub mod input;
mod resolve;
pub mod resolved;
mod tape;

use input::{Claim, ClaimSource, ClaimType, Condition, Expr, NativeV1};
use std::collections::BTreeSet;

pub use resolved::{
    ClaimSlot, Client, PolicyId, ProviderId, ResolvedAtom, ResolvedCondition, ResolvedExpr,
    ResolvedPolicy,
};
pub use tape::{run, validate, Atom, Edge, Test};

pub struct Binding {
    pub name: &'static str,
    pub provider: Option<usize>,
}

fn literal(s: &str) -> bool {
    !s.is_empty() && !s.bytes().any(|b| b.is_ascii_control())
}

fn check_client(client: &Client) -> Result<(), String> {
    let mut seen = BTreeSet::new();
    for field in client.fields {
        if !literal(field.name) || field.name == "sub" || !seen.insert(field.name) {
            return Err(format!(
                "invalid or duplicate claim {:?} on {}",
                field.name, client.name
            ));
        }
        if !field.requires.iter().all(|s| client.scopes.contains(s)) {
            return Err(format!(
                "undeclared scope for {}.{}",
                client.name, field.name
            ));
        }
    }
    Ok(())
}

fn check_expr(
    client: &Client,
    group: Option<&'static str>,
    expr: &Expr,
    depth: usize,
    remaining: &mut usize,
    path: &str,
) -> Result<(), String> {
    if depth > 16 || *remaining == 0 {
        return Err(format!("{path}: exceeds policy limits"));
    }
    *remaining -= 1;
    match expr {
        Expr::All(xs) | Expr::Any(xs) => {
            let op = if matches!(expr, Expr::All(_)) {
                "all"
            } else {
                "any"
            };
            if xs.is_empty() || xs.len() > *remaining {
                return Err(format!("{path}.{op}: invalid number of children"));
            }
            for (i, child) in xs.iter().enumerate() {
                check_expr(
                    client,
                    group,
                    child,
                    depth + 1,
                    remaining,
                    &format!("{path}.{op}[{i}]"),
                )?;
            }
            Ok(())
        }
        Expr::Group(v) | Expr::Claim(_, v) => {
            if !literal(v) {
                return Err(format!("{path}: invalid literal"));
            }
            let name = match expr {
                Expr::Claim("sub", _) => return Ok(()),
                Expr::Claim(key, _) => *key,
                _ => group.ok_or_else(|| format!("{path}: missing groupsClaim"))?,
            };
            if !client.fields.iter().any(|f| f.name == name) {
                return Err(format!("{path}.claim: undeclared field {name:?}"));
            }
            Ok(())
        }
    }
}

fn validate_inputs(
    clients: &[Client],
    bindings: &[Binding],
    inputs: &[NativeV1],
) -> Result<(), String> {
    let mut names = BTreeSet::new();
    if clients.iter().any(|c| !names.insert(c.name)) {
        return Err("duplicate provider".into());
    }
    names.clear();
    if bindings.iter().any(|p| !names.insert(p.name)) {
        return Err("duplicate policy".into());
    }
    for client in clients {
        check_client(client)?;
    }
    let mut iter = inputs.iter();
    for (id, binding) in bindings.iter().enumerate() {
        let Some(provider) = binding.provider else {
            continue;
        };
        let path = format!("services.gate.accessPolicies.{}.oidc", binding.name);
        let client = clients
            .get(provider)
            .ok_or_else(|| format!("{path}: unknown provider"))?;
        let input = iter
            .next()
            .ok_or_else(|| format!("{path}: missing policy"))?;
        if input.id != id
            || input.name != binding.name
            || input.provider != client.name
            || input.group != client.group
        {
            return Err(format!("{path}: policy or provider binding mismatch"));
        }
        if let Some(group) = input.group {
            let field = client.fields.iter().find(|f| f.name == group);
            if !matches!(
                field,
                Some(Claim {
                    source: ClaimSource::IdToken,
                    kind: ClaimType::StringList,
                    requires: [],
                    ..
                })
            ) {
                return Err(format!("{path}: invalid groupsClaim"));
            }
        }
        if let Condition::Require(expr) = &input.condition {
            let mut remaining = 256;
            check_expr(
                client,
                input.group,
                expr,
                1,
                &mut remaining,
                &format!("{path}.allow"),
            )?;
        }
    }
    if iter.next().is_some() {
        return Err("unexpected native policy input".into());
    }
    Ok(())
}

/// Validate all declarations and resolve names once into typed policy trees.
pub fn resolve(
    clients: &[Client],
    bindings: &[Binding],
    inputs: &[NativeV1],
) -> Result<Vec<ResolvedPolicy>, String> {
    validate_inputs(clients, bindings, inputs)?;
    resolve::all::<String>(clients, inputs)
        .ok_or_else(|| "internal error: policy resolution failed after validation".into())
}

pub struct Compiled {
    pub id: usize,
    pub provider: usize,
    pub tests: Option<Vec<Test>>,
}

/// Diagnostic tape compiler sharing the same single-pass resolution as `generate`.
pub fn compile(
    clients: &[Client],
    bindings: &[Binding],
    inputs: &[NativeV1],
) -> Result<Vec<Compiled>, String> {
    let resolved = resolve(clients, bindings, inputs)?;
    resolved
        .into_iter()
        .map(|row| {
            let tests = match &row.condition {
                ResolvedCondition::LoginOnly => None,
                ResolvedCondition::Require(expr) => {
                    let code = tape::lower(expr);
                    let fields = clients[row.provider.0].fields.len();
                    tape::validate(&code, fields)
                        .map_err(|e| format!("policy {}: {e}", row.id.0))?;
                    Some(code)
                }
            };
            Ok(Compiled {
                id: row.id.0,
                provider: row.provider.0,
                tests,
            })
        })
        .collect()
}

/// Primary build-host entry point: resolve once and emit `policies.rs`.
pub fn generate(
    clients: &[Client],
    bindings: &[Binding],
    inputs: &[NativeV1],
) -> Result<String, String> {
    let resolved = resolve(clients, bindings, inputs)?;
    let mut source = String::new();
    emitter::module(&mut source, &resolved);
    Ok(source)
}

#[cfg(test)]
mod tests;
