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

/// Binary search on a strictly ascending slice of node IDs.
pub fn contains_sorted(sorted: &[usize], target: usize) -> bool {
    let mut lo = 0;
    let mut hi = sorted.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let value = sorted[mid];
        if value == target {
            return true;
        }
        if value < target {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    false
}

fn is_strictly_ascending(sorted: &[usize]) -> bool {
    let mut i = 1;
    while i < sorted.len() {
        if sorted[i - 1] >= sorted[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn all_in_sorted(raw: &[usize], sorted: &[usize]) -> bool {
    let mut j = 0;
    while j < raw.len() {
        if !contains_sorted(sorted, raw[j]) {
            return false;
        }
        j += 1;
    }
    true
}

/// Validate that `sorted` is strictly ascending and has the same length and
/// elements as a duplicate-free `raw` slice.
pub fn check_sorted_set(raw: &[usize], sorted: &[usize]) -> bool {
    if raw.len() != sorted.len() {
        return false;
    }
    if !is_strictly_ascending(sorted) {
        return false;
    }
    all_in_sorted(raw, sorted)
}

fn key_before(a: (u8, usize, usize), b: (u8, usize, usize)) -> bool {
    if a.0 != b.0 {
        a.0 < b.0
    } else if a.1 != b.1 {
        a.1 > b.1
    } else {
        a.2 < b.2
    }
}

fn clear_seen(seen: &mut [bool]) {
    let mut i = 0;
    while i < seen.len() {
        seen[i] = false;
        i += 1;
    }
}

/// Validate that `ranked` is strictly ordered by `(kind, Reverse(depth), id)`
/// and contains each original route ID `0..ranked.len()` exactly once.
pub fn check_rank_order(ranked: &[(u8, usize, usize)], seen: &mut [bool]) -> bool {
    if seen.len() != ranked.len() {
        return false;
    }
    clear_seen(seen);
    let mut i = 0;
    while i < ranked.len() {
        let id = ranked[i].2;
        if id >= ranked.len() || seen[id] {
            return false;
        }
        seen[id] = true;
        if i > 0 && !key_before(ranked[i - 1], ranked[i]) {
            return false;
        }
        i += 1;
    }
    true
}
