//! A conservative quotient. Two rows can merge only inside one route
//! state, with the same finish, arity and transfer on every byte.
use super::{Budget, Edge, Graph, Result, Row, WIDTH};
use std::collections::HashMap;

fn remap(row: &Row, classes: &[usize]) -> Row {
    Row {
        count: row.count,
        finish: row.finish.clone(),
        edges: row.edges.map(|e| Edge {
            op: e.op,
            to: classes[e.to],
        }),
    }
}

// Number each block by first occurrence. The initial route projection may
// be sparse because the tagged machine uses a smaller alphabet.
fn refine(rows: &[Row], mut group: Vec<usize>, trial: &mut Budget) -> Result<Vec<usize>> {
    let n = rows.len();
    let routes = 1 + group.iter().copied().max().unwrap();
    trial.reserve((3 * n + routes) * size_of::<usize>())?;
    let mut initial = vec![usize::MAX; routes];
    let mut blocks = 0;
    for k in &mut group {
        if initial[*k] == usize::MAX {
            initial[*k] = blocks;
            blocks += 1;
        }
        *k = initial[*k];
    }
    drop(initial);

    // Splits never introduce new contenders. Reserve once for the largest
    // round, including the finish operands held by the temporary keys.
    let mut first = true;
    while blocks < n {
        trial.spend(2 * n)?;
        let mut counts = vec![0; blocks];
        for &k in &group {
            counts[k] += 1;
        }
        let mut ids = HashMap::new();
        let mut next = Vec::with_capacity(n);
        let mut total = 0;
        for (row, &k) in rows.iter().zip(&group) {
            if counts[k] == 1 {
                next.push(total);
                total += 1;
                continue;
            }
            if first {
                trial.reserve(size_of::<Row>() + size_of_val(row.finish.values.as_slice()))?;
            }
            trial.spend(WIDTH + row.finish.values.len())?;
            // Keep the old block in the key. Interned operation IDs denote
            // structural equality, including parallel copies and clears.
            next.push(*ids.entry((k, remap(row, &group))).or_insert_with(|| {
                total += 1;
                total - 1
            }));
        }
        if total == blocks {
            assert_eq!(next, group);
            break;
        }
        first = false;
        blocks = total;
        group = next;
    }
    Ok(group)
}

impl crate::simulation::MachineRow for Row {
    const WIDTH: usize = super::WIDTH;

    fn same_finish(&self, other: &Self) -> bool {
        self.count == other.count && self.finish == other.finish
    }

    fn edge(&self, column: usize) -> (usize, usize) {
        let e = self.edges[column];
        (e.to, e.op)
    }
}

fn quotient(graph: &Graph, group: &[usize]) -> Option<Graph> {
    let max_group = *group.iter().max()?;
    let mut rows = Vec::with_capacity(1 + max_group);
    for (row, &k) in graph.rows.iter().zip(group) {
        if k == rows.len() {
            rows.push(remap(row, group));
        }
    }
    // Both graphs use exactly the same program pool. Check every transition
    // with the extracted validator; reject invalid quotients cleanly so the
    // optional pass retains the previous verified machine (`applyOptional`).
    if !crate::simulation::check(&graph.rows, &rows, group) {
        return None;
    }
    Some(Graph {
        rows,
        ops: graph.ops.clone(),
    })
}

pub(super) fn reduce(graph: Graph, route: Vec<usize>, budget: &mut Budget) -> Result<Graph> {
    // A tentative partition is never itself a valid fallback.
    let group = budget.optional(|trial| refine(&graph.rows, route, trial))?;
    Ok(match group {
        Some(group) if group.iter().enumerate().any(|(i, &k)| i != k) => {
            quotient(&graph, &group).unwrap_or(graph)
        }
        _ => graph,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tagged::{Finish, Source};
    use std::sync::Arc;

    #[test]
    fn quotient_rejects_invalid_partition_without_panicking() {
        let row = |winner, to| Row {
            count: 0,
            finish: Finish {
                winner,
                values: vec![],
            },
            edges: [Edge { to, op: 0 }; WIDTH],
        };
        let graph = Graph {
            rows: vec![row(None, 1), row(Some(0), 1)],
            ops: vec![Arc::from([] as [Source; 0])],
        };
        // Merging states with distinct winners must be rejected cleanly.
        assert!(quotient(&graph, &[0, 0]).is_none());
        // Identity quotient is accepted.
        assert!(quotient(&graph, &[0, 1]).is_some());
    }
}
