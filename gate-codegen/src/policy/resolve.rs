//! Single-pass policy resolver extracted in verification/aeneas.
//! Resolves provider names, group shorthands, and claim fields once into
//! typed indices and binary expressions consumed by both native emission
//! and the diagnostic tape compiler.
use super::input::{Claim, Condition, Expr, NativeV1};
use super::resolved::{
    ClaimSlot, Client, PolicyId, ProviderId, ResolvedAtom, ResolvedCondition, ResolvedExpr,
    ResolvedPolicy,
};
use crate::source::Writer;

fn find_client<W: Writer<'static>>(clients: &[Client], key: &str, i: usize) -> Option<ProviderId> {
    if i >= clients.len() {
        None
    } else if W::same(clients[i].name, key) {
        Some(ProviderId(i))
    } else {
        find_client::<W>(clients, key, i + 1)
    }
}

fn find_claim<W: Writer<'static>>(fields: &[Claim], key: &str, i: usize) -> Option<ClaimSlot> {
    if i >= fields.len() {
        None
    } else if W::same(fields[i].name, key) {
        Some(ClaimSlot(i))
    } else {
        find_claim::<W>(fields, key, i + 1)
    }
}

// Explicit Option matches avoid closures and Try/ControlFlow desugaring in Charon/Aeneas.
#[allow(clippy::manual_map)]
fn resolve_expr<W: Writer<'static>>(client: Client, expr: Expr) -> Option<ResolvedExpr> {
    match expr {
        Expr::Claim(key, value) => {
            if W::same(key, "sub") {
                Some(ResolvedExpr::Atom(ResolvedAtom::Subject(value)))
            } else {
                match find_claim::<W>(client.fields, key, 0) {
                    Some(slot) => Some(ResolvedExpr::Atom(ResolvedAtom::Member(slot, value))),
                    None => None,
                }
            }
        }
        Expr::Group(value) => match client.group {
            None => None,
            Some(group) => match find_claim::<W>(client.fields, group, 0) {
                Some(slot) => Some(ResolvedExpr::Atom(ResolvedAtom::Member(slot, value))),
                None => None,
            },
        },
        Expr::All(xs) => resolve_list::<W>(client, xs, true, 0),
        Expr::Any(xs) => resolve_list::<W>(client, xs, false, 0),
    }
}

fn resolve_list<W: Writer<'static>>(
    client: Client,
    xs: &[Expr],
    all: bool,
    i: usize,
) -> Option<ResolvedExpr> {
    if i >= xs.len() {
        return None;
    }
    match resolve_expr::<W>(client, xs[i]) {
        None => None,
        Some(head) => {
            if i + 1 == xs.len() {
                Some(head)
            } else {
                match resolve_list::<W>(client, xs, all, i + 1) {
                    None => None,
                    Some(tail) => {
                        if all {
                            Some(ResolvedExpr::Both(Box::new(head), Box::new(tail)))
                        } else {
                            Some(ResolvedExpr::Either(Box::new(head), Box::new(tail)))
                        }
                    }
                }
            }
        }
    }
}

#[allow(clippy::manual_map)]
pub(super) fn one<W: Writer<'static>>(clients: &[Client], row: NativeV1) -> Option<ResolvedPolicy> {
    match find_client::<W>(clients, row.provider, 0) {
        None => None,
        Some(provider) => {
            let client = clients[provider.0];
            match row.condition {
                Condition::LoginOnly => Some(ResolvedPolicy {
                    id: PolicyId(row.id),
                    provider,
                    condition: ResolvedCondition::LoginOnly,
                }),
                Condition::Require(expr) => match resolve_expr::<W>(client, expr) {
                    None => None,
                    Some(body) => Some(ResolvedPolicy {
                        id: PolicyId(row.id),
                        provider,
                        condition: ResolvedCondition::Require(body),
                    }),
                },
            }
        }
    }
}

fn all_from<W: Writer<'static>>(
    clients: &[Client],
    inputs: &[NativeV1],
    i: usize,
    out: &mut Vec<ResolvedPolicy>,
) -> bool {
    if i >= inputs.len() {
        true
    } else {
        match one::<W>(clients, inputs[i]) {
            None => false,
            Some(item) => {
                out.push(item);
                all_from::<W>(clients, inputs, i + 1, out)
            }
        }
    }
}

pub(super) fn all<W: Writer<'static>>(
    clients: &[Client],
    inputs: &[NativeV1],
) -> Option<Vec<ResolvedPolicy>> {
    let mut out = Vec::new();
    if all_from::<W>(clients, inputs, 0, &mut out) {
        Some(out)
    } else {
        None
    }
}
