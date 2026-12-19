//! Resolve the DFA output at an end-of-input boundary.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Exact,
    Regex,
    Prefix,
}

/// Order by kind, descending encoded prefix length and original ID.
/// Each non-ASCII byte becomes three ASCII bytes in a literal.
pub(crate) fn key(kind: Kind, path: &[u8], id: usize) -> (u8, usize, usize) {
    match kind {
        Kind::Exact => (0, 0, id),
        Kind::Regex => (1, 0, id),
        Kind::Prefix => {
            let mut depth = path.len();
            let mut i = 0;
            while i < path.len() {
                if path[i] >= 128 {
                    depth = depth.checked_add(2).expect("encoded prefix too long");
                }
                i += 1;
            }
            (2, depth, id)
        }
    }
}

pub struct Predicate {
    pub id: u32,
    pub accept: usize,
    pub exclusions: Vec<usize>,
}

fn excluded(markers: &[usize], active: &impl Fn(usize) -> bool) -> bool {
    let mut i = 0;
    while i < markers.len() {
        if active(markers[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// The input is in stable priority order. An exclusion defeats only its
/// own rule, and the result is always the original host-local route ID.
pub fn winner(rows: &[Predicate], active: &impl Fn(usize) -> bool) -> Option<u32> {
    let mut i = 0;
    while i < rows.len() {
        let row = &rows[i];
        if active(row.accept) && !excluded(&row.exclusions, active) {
            return Some(row.id);
        }
        i += 1;
    }
    None
}
