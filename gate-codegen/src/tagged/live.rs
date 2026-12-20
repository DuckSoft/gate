//! Propagate one capture-using winner over the reverse DFA. Process
//! winners in ascending order, so the last entry doubles as a visit mark.

pub trait Budget {
    type Error;
    fn visit(&mut self, degree: usize) -> Result<(), Self::Error>;
}

fn seen(set: &[usize], id: usize) -> bool {
    !set.is_empty() && set[set.len() - 1] == id
}

fn enqueue<B: Budget>(
    pred: &[Vec<usize>],
    sets: &mut [Vec<usize>],
    queue: &mut Vec<usize>,
    id: usize,
    nodes: &[usize],
    budget: &mut B,
) -> Result<(), B::Error> {
    let mut i = 0;
    while i < nodes.len() {
        let q = nodes[i];
        if !seen(&sets[q], id) {
            budget.visit(pred[q].len())?;
            sets[q].push(id);
            queue.push(q);
        }
        i += 1;
    }
    Ok(())
}

pub fn propagate<B: Budget>(
    pred: &[Vec<usize>],
    sets: &mut [Vec<usize>],
    id: usize,
    seeds: &[usize],
    budget: &mut B,
) -> Result<(), B::Error> {
    let mut queue = Vec::new();
    enqueue(pred, sets, &mut queue, id, seeds, budget)?;
    let mut i = 0;
    while i < queue.len() {
        let row = &pred[queue[i]];
        enqueue(pred, sets, &mut queue, id, row, budget)?;
        i += 1;
    }
    Ok(())
}

/// A destination live list is a subsequence of its source. Reuse the
/// preceding source index, so a complete edge scans the source only once.
pub fn seek(source: &[usize], mut cursor: usize, id: usize) -> usize {
    while source[cursor] != id {
        cursor += 1;
    }
    cursor
}

/// Record one forward row in the reverse graph and its winner's seed list.
/// The caller deduplicates destinations before charging the edge budget.
pub fn index(
    pred: &mut [Vec<usize>],
    ends: &mut [Vec<usize>],
    row: usize,
    winner: Option<u32>,
    destinations: &[usize],
) {
    if let Some(id) = winner {
        ends[id as usize].push(row);
    }
    let mut i = 0;
    while i < destinations.len() {
        pred[destinations[i]].push(row);
        i += 1;
    }
}

fn strictly_ascending(xs: &[usize], bound: usize) -> bool {
    let mut i = 0;
    let mut prev = 0;
    while i < xs.len() {
        let x = xs[i];
        if x >= bound || (i > 0 && x <= prev) {
            return false;
        }
        prev = x;
        i += 1;
    }
    true
}

fn contains_sorted(xs: &[usize], target: usize) -> bool {
    let mut i = 0;
    while i < xs.len() {
        let x = xs[i];
        if x == target {
            return true;
        }
        if x > target {
            return false;
        }
        i += 1;
    }
    false
}

fn subset_sorted(sub: &[usize], sup: &[usize]) -> bool {
    let mut i = 0;
    let mut j = 0;
    while i < sub.len() {
        if j >= sup.len() {
            return false;
        }
        if sup[j] == sub[i] {
            i += 1;
            j += 1;
        } else if sup[j] < sub[i] {
            j += 1;
        } else {
            return false;
        }
    }
    true
}

fn check_live_edges(sets: &[Vec<usize>], q: usize, next: &impl Fn(usize, usize) -> usize) -> bool {
    let mut k = 0;
    while k < 94 {
        let dst = next(q, k);
        if dst >= sets.len() || !subset_sorted(&sets[dst], &sets[q]) {
            return false;
        }
        k += 1;
    }
    true
}

fn check_live_rows(
    sets: &[Vec<usize>],
    plan_count: usize,
    winner: &impl Fn(usize) -> Option<u32>,
    uses_groups: &impl Fn(usize) -> bool,
    next: &impl Fn(usize, usize) -> usize,
) -> bool {
    let mut q = 0;
    while q < sets.len() {
        if !strictly_ascending(&sets[q], plan_count) {
            return false;
        }
        if let Some(id) = winner(q) {
            let r = id as usize;
            if r >= plan_count {
                return false;
            }
            if uses_groups(r) && !contains_sorted(&sets[q], r) {
                return false;
            }
        }
        if !check_live_edges(sets, q, next) {
            return false;
        }
        q += 1;
    }
    true
}

/// Validate that `sets` is a strictly-ascending, backward-closed liveness
/// invariant covering every capture-using EOF winner.
pub fn check_live(
    sets: &[Vec<usize>],
    plan_count: usize,
    winner: impl Fn(usize) -> Option<u32>,
    uses_groups: impl Fn(usize) -> bool,
    next: impl Fn(usize, usize) -> usize,
) -> bool {
    if sets.is_empty() {
        return false;
    }
    check_live_rows(sets, plan_count, &winner, &uses_groups, &next)
}
