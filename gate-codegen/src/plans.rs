//! Rust syntax for per-route capture expansion. Preserve route indices,
//! including the gaps between routes with templates.
use crate::source::{literal, Writer};

#[derive(Debug, PartialEq)]
pub enum Piece {
    Text(String),
    Group(usize),
}

#[derive(Debug, Default, PartialEq)]
pub struct Template {
    pub pieces: Vec<Piece>,
    /// Group indices in order of first use. Named aliases share slots.
    pub groups: Vec<usize>,
}

fn pieces<'a, W: Writer<'a>>(out: &mut W, entries: &'a [Piece]) {
    let mut i = 0;
    while i < entries.len() {
        match &entries[i] {
            Piece::Text(s) => {
                out.text("Piece::Text(");
                literal(out, s.as_str());
            }
            Piece::Group(k) => {
                out.text("Piece::Group(");
                out.decimal(*k);
            }
        }
        out.text("),");
        i += 1;
    }
}

// An empty slice tells the runtime that no route has a template.
fn has_plan(routes: &[Option<Template>]) -> bool {
    let mut i = 0;
    while i < routes.len() {
        if routes[i].is_some() {
            return true;
        }
        i += 1;
    }
    false
}

pub(crate) fn write<'a, W: Writer<'a>>(out: &mut W, routes: &'a [Option<Template>]) {
    if !has_plan(routes) {
        return;
    }
    let mut i = 0;
    while i < routes.len() {
        if let Some(t) = &routes[i] {
            out.text("Some(&[");
            pieces(out, &t.pieces);
            out.text("]),");
        } else {
            out.text("None,");
        }
        i += 1;
    }
}

/// Use the same capture criterion to select the backend and seed liveness.
pub(crate) fn uses_groups(plan: &Option<Template>) -> bool {
    match plan {
        Some(t) => !t.groups.is_empty(),
        None => false,
    }
}

pub(crate) fn any_groups(routes: &[Option<Template>]) -> bool {
    let mut i = 0;
    while i < routes.len() {
        if uses_groups(&routes[i]) {
            return true;
        }
        i += 1;
    }
    false
}
