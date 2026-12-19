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

/// Classify terminal nodes once when building a rule. Shared nodes have
/// no owner and do not contribute to the activity of any rule.
#[derive(Clone, Copy)]
pub enum Part {
    Main,
    Accept,
    Exclusion,
    Marker,
}

pub type Owner = Option<(usize, Part)>;

pub fn summarize(owners: &[Owner], active: &[usize], states: &mut [Activity]) {
    let mut i = 0;
    while i < active.len() {
        let owner = owners[active[i]];
        if let Some(entry) = owner {
            let (rank, part) = entry;
            match part {
                Part::Main => (),
                Part::Accept => states[rank].accepted = true,
                Part::Exclusion => states[rank].pending = true,
                Part::Marker => states[rank].excluded = true,
            }
        }
        i += 1;
    }
}

/// Shared nodes, including the restart node and the literal trie, are
/// independent of every per-rule cut.
pub fn retain(owner: Owner, states: &[Activity], cut: Option<usize>) -> bool {
    match owner {
        None => true,
        Some((rank, part)) => {
            let excluded = states[rank].excluded;
            let marker = excluded && matches!(part, Part::Marker);
            keep(cut, rank, excluded, marker)
        }
    }
}

/// Mark the terminal nodes once all parts of the predicate are present.
pub fn label(owners: &mut [Owner], rank: usize, accept: usize, exclusions: &[usize]) {
    owners[accept] = Some((rank, Part::Accept));
    let mut i = 0;
    while i < exclusions.len() {
        owners[exclusions[i]] = Some((rank, Part::Marker));
        i += 1;
    }
}
