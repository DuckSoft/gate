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

fn quotient(graph: Graph, group: &[usize]) -> Graph {
    let mut rows = Vec::with_capacity(1 + *group.iter().max().unwrap());
    assert_eq!(group[0], 0);
    // Recheck the complete simulation against every original row. This is
    // also required for singletons whose outgoing targets were renumbered.
    for (row, &k) in graph.rows.iter().zip(group) {
        let mapped = remap(row, group);
        if k == rows.len() {
            rows.push(mapped);
        } else {
            assert_eq!(rows[k], mapped, "invalid TDFA quotient");
        }
    }
    Graph {
        rows,
        ops: graph.ops,
    }
}

pub(super) fn reduce(graph: Graph, route: Vec<usize>, remaining: &Budget) -> Graph {
    let mut trial = Budget {
        work: remaining.work.min(20_000_000),
        bytes: remaining.bytes.min(32 << 20),
    };
    // Exhaustion can only abandon this optional reduction. In particular,
    // the provisional partition is never itself a valid fallback.
    match refine(&graph.rows, route, &mut trial) {
        Ok(group) if group.iter().enumerate().any(|(i, &k)| i != k) => quotient(graph, &group),
        _ => graph,
    }
}
