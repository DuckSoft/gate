//! Host-side compiler for Gate's positive OIDC predicates. Both output
//! forms consume one resolved tree. Only native code runs in the proxy.
pub mod input;
mod tape;
use input::{Claim, ClaimSource, ClaimType, Condition, Expr, NativeV1};
use std::collections::BTreeMap;
use std::fmt::Write;
pub use tape::{run, validate, Atom, Edge, Test};

pub struct Client {
    pub group: Option<&'static str>,
    pub name: &'static str,
    pub fields: &'static [Claim],
    pub scopes: &'static [&'static str],
}
pub struct Binding {
    pub name: &'static str,
    pub provider: Option<usize>,
}

type Slots = BTreeMap<&'static str, usize>;

fn literal(s: &str) -> bool {
    !s.is_empty() && !s.bytes().any(|b| b.is_ascii_control())
}

fn slots(client: &Client) -> Result<Slots, String> {
    let mut slots = Slots::new();
    for (i, field) in client.fields.iter().enumerate() {
        if !literal(field.name) || field.name == "sub" || slots.insert(field.name, i).is_some() {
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
    Ok(slots)
}

enum Resolved {
    Atom(Atom),
    Branch {
        all: bool,
        children: Vec<Resolved>,
        leaves: usize,
    },
}

impl Resolved {
    fn leaves(&self) -> usize {
        match self {
            Self::Atom(_) => 1,
            Self::Branch { leaves, .. } => *leaves,
        }
    }

    fn native(&self, out: &mut String, parent: Option<bool>) {
        match self {
            Self::Atom(Atom::Subject(value)) => {
                out.push_str("_claims.subject(");
                literal_source(out, value);
                out.push(')');
            }
            Self::Atom(Atom::Member(slot, value)) => {
                write!(out, "_claims.contains({slot}, ").unwrap();
                literal_source(out, value);
                out.push(')');
            }
            Self::Branch { all, children, .. } => {
                // Preserve order and group only at changes of operator. This
                // gives the same spelling for lists and their binary folds.
                let wrap = parent.is_some_and(|op| op != *all);
                if wrap {
                    out.push('(');
                }
                for (i, child) in children.iter().enumerate() {
                    if i > 0 {
                        out.push_str(if *all { " && " } else { " || " });
                    }
                    child.native(out, Some(*all));
                }
                if wrap {
                    out.push(')');
                }
            }
        }
    }
}

// A stable ASCII representation, independent of Rust's Debug formatting.
fn literal_source(out: &mut String, value: &str) {
    out.push('"');
    for ch in value.chars() {
        match ch {
            '"' | '\\' => {
                out.push('\\');
                out.push(ch);
            }
            ' '..='~' => out.push(ch),
            _ => out.extend(ch.escape_unicode()),
        }
    }
    out.push('"');
}

struct Resolver<'a> {
    slots: &'a Slots,
    group: Option<&'static str>,
    remaining: usize,
}
impl Resolver<'_> {
    fn resolve(&mut self, expr: &Expr, depth: usize, path: &str) -> Result<Resolved, String> {
        if depth > 16 || self.remaining == 0 {
            return Err(format!("{path}: exceeds policy limits"));
        }
        self.remaining -= 1;
        match expr {
            Expr::All(xs) | Expr::Any(xs) => {
                let all = matches!(expr, Expr::All(_));
                let op = if all { "all" } else { "any" };
                if xs.is_empty() || xs.len() > self.remaining {
                    return Err(format!("{path}.{op}: invalid number of children"));
                }
                let mut children = Vec::with_capacity(xs.len());
                for (i, child) in xs.iter().enumerate() {
                    children.push(self.resolve(child, depth + 1, &format!("{path}.{op}[{i}]"))?);
                }
                if children.len() == 1 {
                    return Ok(children.remove(0));
                }
                let leaves = children.iter().map(Resolved::leaves).sum();
                Ok(Resolved::Branch {
                    all,
                    children,
                    leaves,
                })
            }
            Expr::Group(v) | Expr::Claim(_, v) => {
                if !literal(v) {
                    return Err(format!("{path}: invalid literal"));
                }
                let name = match expr {
                    Expr::Claim("sub", _) => return Ok(Resolved::Atom(Atom::Subject(v))),
                    Expr::Claim(key, _) => *key,
                    _ => self
                        .group
                        .ok_or_else(|| format!("{path}: missing groupsClaim"))?,
                };
                let slot = *self
                    .slots
                    .get(name)
                    .ok_or_else(|| format!("{path}.claim: undeclared field {name:?}"))?;
                Ok(Resolved::Atom(Atom::Member(slot, v)))
            }
        }
    }
}

pub struct Compiled {
    pub id: usize,
    pub provider: usize,
    pub tests: Option<Vec<Test>>,
    pub native: String,
}

// Walk the entire policy table, checking completeness even for unused policies.
pub fn compile(
    clients: &[Client],
    bindings: &[Binding],
    inputs: &[NativeV1],
) -> Result<Vec<Compiled>, String> {
    let mut names = std::collections::BTreeSet::new();
    if clients.iter().any(|c| !names.insert(c.name)) {
        return Err("duplicate provider".into());
    }
    names.clear();
    if bindings.iter().any(|p| !names.insert(p.name)) {
        return Err("duplicate policy".into());
    }
    let schemas = clients.iter().map(slots).collect::<Result<Vec<_>, _>>()?;
    let mut inputs = inputs.iter();
    let mut result = Vec::new();
    for (id, binding) in bindings.iter().enumerate() {
        let Some(provider) = binding.provider else {
            continue;
        };
        let path = format!("services.gate.accessPolicies.{}.oidc", binding.name);
        let client = clients
            .get(provider)
            .ok_or_else(|| format!("{path}: unknown provider"))?;
        let input = inputs
            .next()
            .ok_or_else(|| format!("{path}: missing policy"))?;
        if input.id != id
            || input.name != binding.name
            || input.provider != client.name
            || input.group != client.group
        {
            return Err(format!("{path}: policy or provider binding mismatch"));
        }
        let slots = &schemas[provider];
        if let Some(group) = input.group {
            let field = slots.get(group).map(|&idx| &client.fields[idx]);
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
        let mut native = String::new();
        let tests = match &input.condition {
            Condition::LoginOnly => {
                native.push_str("true");
                None
            }
            Condition::Require(expr) => {
                let tree = Resolver {
                    slots,
                    group: input.group,
                    remaining: 256,
                }
                .resolve(expr, 1, &format!("{path}.allow"))?;
                tree.native(&mut native, None);
                let code = tape::lower(&tree);
                tape::validate(&code, client.fields.len()).map_err(|e| format!("{path}: {e}"))?;
                Some(code)
            }
        };
        result.push(Compiled {
            id,
            provider,
            tests,
            native,
        });
    }
    if inputs.next().is_some() {
        return Err("unexpected native policy input".into());
    }
    Ok(result)
}

pub fn dispatch(rows: &[Compiled]) -> String {
    let mut source = String::from(
        "#[allow(dead_code)]\n\
         pub trait Claims {\n\
         fn subject(&self, value: &str) -> bool;\n\
         fn contains(&self, slot: usize, value: &str) -> bool;\n\
         }\n",
    );
    if rows.is_empty() {
        source.push_str("pub fn decide<C: Claims>(_: usize, _: usize, _: &C) -> bool { false }\n");
        return source;
    }
    source.push_str(
        "#[allow(clippy::eq_op, clippy::nonminimal_bool, clippy::match_like_matches_macro)]\n\
         pub fn decide<C: Claims>(id: usize, provider: usize, _claims: &C) -> bool {\n\
         match (id, provider) {\n",
    );
    for row in rows {
        writeln!(source, "({}, {}) => {},", row.id, row.provider, row.native).unwrap();
    }
    source.push_str("_ => false,\n}\n}\n");
    source
}

#[cfg(test)]
mod tests;
