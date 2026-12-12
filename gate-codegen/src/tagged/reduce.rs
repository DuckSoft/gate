use super::{
    limit,
    relations::{self, ABSENT, EQUAL, LESS},
    Budget, Edge, Finish, Graph, Programs, Result, Row, Source, MAX_REGISTERS, WIDTH,
};
use std::collections::HashMap;

// Inverse data flow. A register matters iff a finish can read it after
// following a sequence of copies. Overwrites break the dependency.
fn live(graph: &Graph, budget: &mut Budget) -> Result<Vec<Vec<bool>>> {
    let mut inputs = vec![vec![]; graph.rows.len()];
    let mut used = vec![];
    let mut pending = vec![];
    for (i, r) in graph.rows.iter().enumerate() {
        budget.reserve(r.count * (size_of::<Source>() + size_of::<usize>() + 1))?;
        let mut mask = vec![false; r.count];
        for x in &r.finish.values {
            if let Source::Old(k) = x {
                if !std::mem::replace(&mut mask[*k], true) {
                    pending.push((i, *k));
                }
            }
        }
        used.push(mask);
        let mut edges = r.edges;
        edges.sort_unstable();
        for (j, e) in edges.iter().enumerate() {
            if j == 0 || edges[j - 1] != *e {
                inputs[e.to].push((i, e.op));
            }
        }
    }
    while let Some((dest, d)) = pending.pop() {
        budget.spend(inputs[dest].len())?;
        for &(src, op) in &inputs[dest] {
            if let Source::Old(k) = graph.ops[op][d] {
                if !std::mem::replace(&mut used[src][k], true) {
                    pending.push((src, k));
                }
            }
        }
    }
    Ok(used)
}

#[derive(Default)]
struct Layout {
    // None means dead. Some(Unset) means live but provably always missing.
    read: Vec<Option<Source>>,
    keep: Vec<usize>,
}

impl Layout {
    fn rename(&self, x: Source) -> Source {
        match x {
            Source::Old(i) => self.read[i].expect("live destination reads dead source"),
            x => x,
        }
    }
}

fn project(graph: Graph, layout: &[Layout], budget: &mut Budget) -> Result<Graph> {
    let mut programs = Programs::default();
    let mut rows = vec![];
    for (i, row) in graph.rows.into_iter().enumerate() {
        let src = &layout[i];
        let finish = Finish {
            winner: row.finish.winner,
            values: row
                .finish
                .values
                .into_iter()
                .map(|x| src.rename(x))
                .collect(),
        };
        let mut edges = row.edges;
        for e in &mut edges {
            let old = &graph.ops[e.op];
            let keep = &layout[e.to].keep;
            budget.spend(keep.len())?;
            let values = keep.iter().map(|&k| src.rename(old[k])).collect();
            e.op = programs.intern(values, budget)?;
        }
        rows.push(Row {
            count: src.keep.len(),
            finish,
            edges,
        });
    }
    Ok(Graph {
        rows,
        ops: programs.data,
    })
}

fn compact(graph: Graph, budget: &mut Budget) -> Result<Graph> {
    let mut layouts = vec![];
    for mask in live(&graph, budget)? {
        let mut l = Layout::default();
        for (k, used) in mask.into_iter().enumerate() {
            l.read.push(used.then(|| {
                l.keep.push(k);
                Source::Old(l.keep.len() - 1)
            }));
        }
        layouts.push(l);
    }
    project(graph, &layouts, budget)
}

fn share(graph: Graph, budget: &mut Budget) -> Result<Graph> {
    // Optional optimization. Limit pair analysis independently so a large
    // matrix never prevents generation of a correct unshared selector.
    let mut trial = Budget {
        bytes: budget.bytes.min(32 << 20),
        work: budget.work.min(20_000_000),
    };
    let initial = trial.work;
    let result = relations::analyze(&graph, &mut trial);
    budget.spend(initial - trial.work)?;
    let Ok(facts) = result else { return Ok(graph) };
    let mut layouts = vec![];
    for (row, f) in graph.rows.iter().zip(&facts) {
        for pair in row.finish.values.as_chunks::<2>().0 {
            assert_eq!(
                f.read(pair[0], pair[1]) & !(ABSENT | LESS | EQUAL),
                0,
                "invalid group boundaries"
            );
        }
        let mut l = Layout::default();
        for k in 0..row.count {
            let x = Source::Old(k);
            let value = if f.read(x, x) == ABSENT {
                Source::Unset
            } else if let Some(i) = l
                .keep
                .iter()
                .position(|&prev| f.read(x, Source::Old(prev)) & !(ABSENT | EQUAL) == 0)
            {
                Source::Old(i)
            } else {
                l.keep.push(k);
                Source::Old(l.keep.len() - 1)
            };
            l.read.push(Some(value));
        }
        layouts.push(l);
    }
    drop(facts);
    project(graph, &layouts, budget)
}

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

// Programs are interned, so equality of op IDs is structural equality.
// Stable first occurrence numbering keeps the initial row at zero.
fn minimize(graph: Graph, budget: &mut Budget) -> Result<Graph> {
    let mut group = vec![0; graph.rows.len()];
    loop {
        budget.spend(graph.rows.len() * WIDTH)?;
        let mut ids = HashMap::new();
        let mut reps = Vec::new();
        let mut new = Vec::new();
        for (i, row) in graph.rows.iter().enumerate() {
            new.push(*ids.entry(remap(row, &group)).or_insert_with(|| {
                reps.push(i);
                reps.len() - 1
            }));
        }
        if group == new {
            drop(ids);
            let rows: Vec<_> = reps
                .iter()
                .map(|&i| remap(&graph.rows[i], &group))
                .collect();
            for (row, &k) in graph.rows.iter().zip(&group) {
                assert_eq!(remap(row, &group), rows[k]);
            }
            return Ok(Graph {
                rows,
                ops: graph.ops,
            });
        }
        group = new;
    }
}

pub(super) fn reduce(graph: Graph, budget: &mut Budget) -> Result<Graph> {
    let compacted = compact(graph, budget)?;
    let shared = share(compacted, budget)?;
    if shared.rows.iter().any(|r| r.count > MAX_REGISTERS) {
        return Err(limit("live capture registers", MAX_REGISTERS));
    }
    minimize(shared, budget)
}
