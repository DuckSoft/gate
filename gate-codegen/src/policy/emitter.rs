//! Native generator extracted in verification/aeneas.
//! Consumes only the typed resolved IR produced once by `resolve::all`.
//! No provider or claim name resolution happens during code emission.
use super::resolved::{ResolvedAtom, ResolvedCondition, ResolvedExpr, ResolvedPolicy};
use crate::source::{literal, Writer};

fn wrapped(parent: Option<bool>, all: bool) -> bool {
    match parent {
        Some(p) => p != all,
        None => false,
    }
}

fn paren<W: Writer<'static>>(out: &mut W, parent: Option<bool>, all: bool, ch: char) {
    if wrapped(parent, all) {
        out.character(ch);
    }
}

fn atom<W: Writer<'static>>(out: &mut W, a: ResolvedAtom) {
    match a {
        ResolvedAtom::Subject(value) => {
            out.text("_claims.subject(");
            literal(out, value);
            out.character(')');
        }
        ResolvedAtom::Member(slot, value) => {
            out.text("_claims.contains(");
            out.decimal(slot.0);
            out.text(", ");
            literal(out, value);
            out.character(')');
        }
    }
}

fn expression<W: Writer<'static>>(out: &mut W, expr: &ResolvedExpr, parent: Option<bool>) {
    match expr {
        ResolvedExpr::Atom(a) => atom(out, *a),
        ResolvedExpr::Both(left, right) => {
            paren(out, parent, true, '(');
            expression(out, left, Some(true));
            out.text(" && ");
            expression(out, right, Some(true));
            paren(out, parent, true, ')');
        }
        ResolvedExpr::Either(left, right) => {
            paren(out, parent, false, '(');
            expression(out, left, Some(false));
            out.text(" || ");
            expression(out, right, Some(false));
            paren(out, parent, false, ')');
        }
    }
}

fn condition<W: Writer<'static>>(out: &mut W, cond: &ResolvedCondition) {
    match cond {
        ResolvedCondition::LoginOnly => out.text("true"),
        ResolvedCondition::Require(expr) => expression(out, expr, None),
    }
}

fn arm<W: Writer<'static>>(out: &mut W, row: &ResolvedPolicy) {
    out.character('(');
    out.decimal(row.id.0);
    out.text(", ");
    out.decimal(row.provider.0);
    out.text(") => ");
    condition(out, &row.condition);
    out.text(",\n");
}

fn rows<W: Writer<'static>>(out: &mut W, policies: &[ResolvedPolicy], i: usize) {
    if i < policies.len() {
        arm(out, &policies[i]);
        rows(out, policies, i + 1);
    }
}

pub(super) fn module<W: Writer<'static>>(out: &mut W, policies: &[ResolvedPolicy]) {
    out.text("#[allow(dead_code)]\npub trait Claims {\nfn subject(&self, value: &str) -> bool;\nfn contains(&self, slot: usize, value: &str) -> bool;\n}\n");
    if policies.is_empty() {
        out.text("pub fn decide<C: Claims>(_: usize, _: usize, _: &C) -> bool { false }\n");
    } else {
        out.text("#[allow(clippy::eq_op, clippy::nonminimal_bool, clippy::match_like_matches_macro)]\npub fn decide<C: Claims>(id: usize, provider: usize, _claims: &C) -> bool {\nmatch (id, provider) {\n");
        rows(out, policies, 0);
        out.text("_ => false,\n}\n}\n");
    }
}
