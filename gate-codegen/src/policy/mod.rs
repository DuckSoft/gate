//! Host-side compiler for Gate's positive OIDC predicates. Validation and
//! the test tape can reject an input. Native generation reads the original
//! declarations, never the resolver's intermediate representation.
mod emitter;
pub mod input;
mod tape;
use input::{Claim, ClaimSource, ClaimType, Condition, Expr, NativeV1};
use std::collections::BTreeMap;
use std::fmt::Write;
pub use tape::{run, validate, Atom, Edge, Test};

pub use emitter::Client;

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
}

// The standard-library boundary for the extracted native generator.
impl emitter::Writer for String {
    type Chars = std::str::Chars<'static>;

    fn same(a: &str, b: &str) -> bool {
        a == b
    }
    fn code(ch: char) -> u32 {
        ch as u32
    }
    fn chars(value: &'static str) -> Self::Chars {
        value.chars()
    }
    fn next(iter: &mut Self::Chars) -> Option<char> {
        iter.next()
    }
    fn text(&mut self, value: &str) {
        self.push_str(value);
    }
    fn decimal(&mut self, index: usize) {
        write!(self, "{index}").unwrap();
    }
    fn character(&mut self, ch: char) {
        self.push(ch);
    }
    fn unicode(&mut self, ch: char) {
        self.extend(ch.escape_unicode());
    }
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
        let tests = match &input.condition {
            Condition::LoginOnly => None,
            Condition::Require(expr) => {
                let tree = Resolver {
                    slots,
                    group: input.group,
                    remaining: 256,
                }
                .resolve(expr, 1, &format!("{path}.allow"))?;
                let code = tape::lower(&tree);
                tape::validate(&code, client.fields.len()).map_err(|e| format!("{path}: {e}"))?;
                Some(code)
            }
        };
        result.push(Compiled {
            id,
            provider,
            tests,
        });
    }
    if inputs.next().is_some() {
        return Err("unexpected native policy input".into());
    }
    Ok(result)
}

/// Validate all declarations before emitting any part of policies.rs.
pub fn generate(
    clients: &[Client],
    bindings: &[Binding],
    inputs: &[NativeV1],
) -> Result<String, String> {
    compile(clients, bindings, inputs)?;
    let mut source = String::new();
    emitter::module(&mut source, clients, inputs);
    Ok(source)
}

#[cfg(test)]
mod tests;
