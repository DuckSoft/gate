//! Native generator extracted in verification/aeneas. Inputs are immutable
//! Nix declarations. Only standard string operations cross the Writer boundary.
use super::input::{Claim, Condition, Expr, NativeV1};

#[derive(Clone, Copy)]
pub struct Client {
    pub group: Option<&'static str>,
    pub name: &'static str,
    pub fields: &'static [Claim],
    pub scopes: &'static [&'static str],
}

pub(super) trait Writer {
    type Chars;
    fn same(a: &str, b: &str) -> bool;
    fn code(ch: char) -> u32;
    fn chars(value: &'static str) -> Self::Chars;
    fn next(iter: &mut Self::Chars) -> Option<char>;
    fn text(&mut self, value: &str);
    fn decimal(&mut self, index: usize);
    fn character(&mut self, c: char);
    fn unicode(&mut self, c: char);
}

trait Named {
    fn name(&self) -> &'static str;
}

impl Named for Client {
    fn name(&self) -> &'static str {
        self.name
    }
}
impl Named for Claim {
    fn name(&self) -> &'static str {
        self.name
    }
}

// The earlier validation checked presence and uniqueness. A missing
// name here is an internal error and must never fall through to a default.
fn index<W: Writer, T: Named>(entries: &[T], key: &str) -> usize {
    let mut i = 0;
    while i < entries.len() && !W::same(entries[i].name(), key) {
        i += 1;
    }
    assert!(i < entries.len());
    i
}

fn literal<W: Writer>(out: &mut W, value: &'static str) {
    out.character('"');
    let mut chars = W::chars(value);
    while let Some(ch) = W::next(&mut chars) {
        if W::code(ch) == 34 || W::code(ch) == 92 {
            out.text("\\");
            out.character(ch);
        } else if 32 <= W::code(ch) && W::code(ch) <= 126 {
            out.character(ch);
        } else {
            out.unicode(ch);
        }
    }
    out.character('"');
}

fn member<W: Writer>(out: &mut W, fields: &[Claim], key: &str, value: &'static str) {
    out.text("_claims.contains(");
    out.decimal(index::<W, _>(fields, key));
    out.text(", ");
    literal(out, value);
    out.character(')');
}

fn expression<W: Writer>(out: &mut W, client: Client, expr: Expr, parent: Option<bool>) {
    match expr {
        Expr::Claim(key, value) => {
            if W::same(key, "sub") {
                out.text("_claims.subject(");
                literal(out, value);
                out.character(')');
            } else {
                member(out, client.fields, key, value);
            }
        }
        Expr::Group(value) => member(out, client.fields, client.group.unwrap(), value),
        Expr::All(xs) => branch(out, client, xs, parent, true),
        Expr::Any(xs) => branch(out, client, xs, parent, false),
    }
}

fn wrapped(parent: Option<bool>, all: bool) -> bool {
    match parent {
        Some(p) => p != all,
        None => false,
    }
}

fn paren<W: Writer>(out: &mut W, parent: Option<bool>, all: bool, ch: char) {
    if wrapped(parent, all) {
        out.character(ch);
    }
}

fn separator<W: Writer>(out: &mut W, all: bool, i: usize) {
    if i != 0 {
        out.text(if all { " && " } else { " || " });
    }
}

fn branch<W: Writer>(out: &mut W, client: Client, xs: &[Expr], parent: Option<bool>, all: bool) {
    if xs.len() == 1 {
        expression(out, client, xs[0], parent);
    } else {
        assert!(xs.len() > 1);
        paren(out, parent, all, '(');
        siblings(out, client, xs, all, 0);
        paren(out, parent, all, ')');
    }
}

// Validation bounds the whole expression to 256 nodes, including siblings.
// Iterate over policies separately since their number has no such limit.
fn siblings<W: Writer>(out: &mut W, client: Client, xs: &[Expr], all: bool, i: usize) {
    if i < xs.len() {
        separator(out, all, i);
        expression(out, client, xs[i], Some(all));
        siblings(out, client, xs, all, i + 1);
    }
}

fn arm<W: Writer>(out: &mut W, clients: &[Client], row: NativeV1) {
    let provider = index::<W, _>(clients, row.provider);
    out.character('(');
    out.decimal(row.id);
    out.text(", ");
    out.decimal(provider);
    out.text(") => ");
    let c = clients[provider];
    match row.condition {
        Condition::LoginOnly => out.text("true"),
        Condition::Require(expr) => expression(out, c, expr, None),
    }
    out.text(",\n");
}

// Keep the unbounded loop generic so it never borrows the slices inside
// a row. Charon can then translate the loop and the row independently.
trait Row: Copy {
    type Context;
    fn write<W: Writer>(self, out: &mut W, context: &[Self::Context]);
}

impl Row for NativeV1 {
    type Context = Client;
    fn write<W: Writer>(self, out: &mut W, context: &[Client]) {
        arm(out, context, self)
    }
}

fn rows<W: Writer, T: Row>(out: &mut W, ctx: &[T::Context], inputs: &[T]) {
    let mut i = 0;
    while i < inputs.len() {
        inputs[i].write(out, ctx);
        i += 1;
    }
}

pub(super) fn module<W: Writer>(out: &mut W, clients: &[Client], inputs: &[NativeV1]) {
    out.text("#[allow(dead_code)]\npub trait Claims {\nfn subject(&self, value: &str) -> bool;\nfn contains(&self, slot: usize, value: &str) -> bool;\n}\n");
    if inputs.is_empty() {
        out.text("pub fn decide<C: Claims>(_: usize, _: usize, _: &C) -> bool { false }\n");
    } else {
        out.text("#[allow(clippy::eq_op, clippy::nonminimal_bool, clippy::match_like_matches_macro)]\npub fn decide<C: Claims>(id: usize, provider: usize, _claims: &C) -> bool {\nmatch (id, provider) {\n");
        rows(out, clients, inputs);
        out.text("_ => false,\n}\n}\n");
    }
}
