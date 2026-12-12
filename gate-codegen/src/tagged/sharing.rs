//! Must-equality of registers at each row. Class zero is the missing
//! value. On every incoming edge the current boundary is a fresh class,
//! distinct from every old offset. An arrival can only split old classes.
use super::{Budget, Graph, Result, Source, WIDTH};
use std::collections::{HashMap, VecDeque};

// A pair of labels is equal exactly when the old and incoming partitions
// both agree. On the first arrival all previous labels are unconstrained.
fn intersect(old: Option<&[usize]>, source: &[usize], op: &[Source]) -> Vec<usize> {
    let mut classes = HashMap::new();
    op.iter()
        .enumerate()
        .map(|(k, v)| {
            let before = old.map_or(0, |p| p[k]);
            let incoming = match *v {
                Source::Unset => 0,
                Source::Old(j) => source[j],
                Source::Boundary => usize::MAX,
            };
            if (before, incoming) == (0, 0) {
                return 0;
            }
            let next = classes.len() + 1;
            *classes.entry((before, incoming)).or_insert(next)
        })
        .collect()
}

pub(super) fn analyze(graph: &Graph, budget: &mut Budget) -> Result<Vec<Vec<usize>>> {
    let n = graph.rows.len();
    budget.reserve(n * (size_of::<Option<Vec<usize>>>() + size_of::<usize>() + 1))?;
    for row in &graph.rows {
        budget.reserve(row.count * size_of::<usize>())?;
    }
    // None is unreachable so far. A reached zero-width row must still
    // propagate its outgoing writes, exactly once on first discovery.
    let mut facts = vec![None; n];
    facts[0] = Some(Vec::new());
    let mut pending = VecDeque::from([0]);
    let mut queued = vec![false; n];
    while let Some(s) = pending.pop_front() {
        queued[s] = false;
        budget.spend(WIDTH + graph.rows[s].count)?;
        let prev = facts[s].as_ref().unwrap().clone();
        let mut edges = graph.rows[s].edges;
        edges.sort_unstable();
        for (i, e) in edges.iter().enumerate() {
            if i > 0 && edges[i - 1] == *e {
                continue;
            }
            let op = &graph.ops[e.op];
            budget.spend(1 + op.len())?;
            let row = &mut facts[e.to];
            let next = intersect(row.as_deref(), &prev, op);
            if row.as_ref() != Some(&next) {
                *row = Some(next);
                if !queued[e.to] {
                    queued[e.to] = true;
                    pending.push_back(e.to);
                }
            }
        }
    }
    Ok(facts.into_iter().map(Option::unwrap).collect())
}

#[cfg(test)]
pub(super) fn compare(graph: &Graph) {
    // The independent relation analysis tracks order and missing values as
    // well as equality. Compare every pair, including the missing constant.
    use super::relations::{self, ABSENT, EQUAL};
    let facts = relations::analyze(graph, &mut Budget::new()).unwrap();
    let partitions = analyze(graph, &mut Budget::new()).unwrap();
    for (f, p) in facts.iter().zip(partitions) {
        let names = std::iter::once((Source::Unset, 0))
            .chain(p.into_iter().enumerate().map(|(i, k)| (Source::Old(i), k)));
        for (x, i) in names.clone() {
            for (y, j) in names.clone() {
                assert_eq!(i == j, f.read(x, y) & !(ABSENT | EQUAL) == 0);
            }
        }
    }
}
