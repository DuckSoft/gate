//! Group consecutive byte keys into inclusive Rust match patterns.
use super::Writer;

fn part(out: &mut impl Writer, first: bool, start: usize, end: usize) {
    if !first {
        out.text("|");
    }
    out.decimal(start);
    if start != end {
        out.text("..=");
        out.decimal(end);
    }
}

pub(crate) fn lower(out: &mut impl Writer, keys: &[usize]) {
    if keys.is_empty() {
        return;
    }
    let mut first = true;
    let mut start = keys[0];
    let mut end = start;
    let mut i = 1;
    while i < keys.len() {
        let b = keys[i];
        if b != end + 1 {
            part(out, first, start, end);
            first = false;
            start = b;
        }
        end = b;
        i += 1;
    }
    part(out, first, start, end);
}
