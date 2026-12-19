//! Resolve the DFA output at an end-of-input boundary.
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
