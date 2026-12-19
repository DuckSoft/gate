//! Prune rule-owned NFA nodes after closure, before interning the subset.
#[derive(Clone, Default)]
pub struct Activity {
    pub accepted: bool,
    pub excluded: bool,
    pub pending: bool,
}

/// A matched rule can dominate later rules once all of its anchored
/// exclusions have failed. Accept and exclusion markers are sticky.
pub fn dominator(states: &[Activity]) -> Option<usize> {
    let mut i = 0;
    while i < states.len() {
        let row = &states[i];
        if row.accepted && !row.excluded && !row.pending {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Retain a matched exclusion even when discarding the main expression.
/// A search can restart from the shared root at any later boundary.
pub fn keep(cut: Option<usize>, rank: usize, excluded: bool, marker: bool) -> bool {
    if let Some(limit) = cut {
        if rank > limit {
            return false;
        }
    }
    !excluded || marker
}
