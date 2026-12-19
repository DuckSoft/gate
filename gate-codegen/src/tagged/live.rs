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
