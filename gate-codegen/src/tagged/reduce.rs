use super::{
    build::Raw, control, limit, sharing, Budget, Finish, Graph, Programs, Result, Row, Source,
    MAX_REGISTERS,
};

// Inverse data flow. A register matters iff a finish can read it after
// following a sequence of copies. Overwrites break the dependency.
fn live(graph: &Graph, budget: &mut Budget) -> Result<Vec<Vec<bool>>> {
    budget.reserve(
        graph.rows.len()
            * (size_of::<Layout>() + size_of::<Vec<bool>>() + size_of::<Vec<(usize, usize)>>()),
    )?;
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
                budget.reserve(size_of::<(usize, usize)>())?;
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

// A layout is a certificate. Interpreting the new row through read[]
// must recover every retained old cell, including non-representatives.
// Pull each obligation back across the edge and compare symbolic operands
// in the source bank. There is no dependency on the analysis that proposed
// the layout. Simultaneous assignment makes this an induction on prefixes.
fn check_edge(src: &Layout, dst: &Layout, old: &[Source], new: &[Source]) {
    assert_eq!(old.len(), dst.read.len());
    assert_eq!(new.len(), dst.keep.len());
    for (value, slot) in old.iter().zip(&dst.read) {
        let actual = match *slot {
            None => continue,
            Some(Source::Unset) => Source::Unset,
            Some(Source::Old(k)) => new[k],
            Some(Source::Boundary) => unreachable!("a saved offset cannot be fresh"),
        };
        assert_eq!(src.rename(*value), actual, "invalid register projection");
    }
}

fn project(graph: &Graph, layout: &[Layout], budget: &mut Budget) -> Result<Graph> {
    let mut programs = Programs::default();
    let mut rows = Vec::with_capacity(graph.rows.len());
    for (i, row) in graph.rows.iter().enumerate() {
        let src = &layout[i];
        let finish = Finish {
            winner: row.finish.winner,
            values: row.finish.values.iter().map(|&x| src.rename(x)).collect(),
        };
        let mut edges = row.edges;
        for e in &mut edges {
            let old = &graph.ops[e.op];
            let dst = &layout[e.to];
            budget.spend(old.len() + dst.keep.len())?;
            let values = dst.keep.iter().map(|&k| src.rename(old[k])).collect();
            e.op = programs.intern(values, budget)?;
            check_edge(src, dst, old, &programs.data[e.op]);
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
    project(&graph, &layouts, budget)
}

fn share(graph: &Graph, trial: &mut Budget) -> Result<Option<Graph>> {
    let facts = sharing::analyze(graph, trial)?;
    if facts.iter().all(|p| p.iter().copied().eq(1..=p.len())) {
        return Ok(None);
    }
    trial.reserve(graph.rows.len() * size_of::<Layout>())?;
    let mut layouts = Vec::with_capacity(graph.rows.len());
    for classes in facts {
        trial.reserve(classes.len() * (size_of::<Option<Source>>() + size_of::<usize>()))?;
        let mut l = Layout::default();
        for (i, class) in classes.into_iter().enumerate() {
            // Classes are dense in order of first occurrence.
            if class > l.keep.len() {
                l.keep.push(i);
            }
            l.read.push(Some(match class {
                0 => Source::Unset,
                k => Source::Old(k - 1),
            }));
        }
        layouts.push(l);
    }
    project(graph, &layouts, trial).map(Some)
}

pub(super) fn reduce(raw: Raw, budget: &mut Budget) -> Result<Graph> {
    let compacted = compact(raw.graph, budget)?;
    let shared = budget
        .optional(|trial| share(&compacted, trial))?
        .flatten()
        .unwrap_or(compacted);
    if shared.rows.iter().any(|r| r.count > MAX_REGISTERS) {
        return Err(limit("live capture registers", MAX_REGISTERS));
    }
    control::reduce(shared, raw.route, budget)
}

#[cfg(test)]
mod tests {
    use super::*;
    use Source::*;

    #[test]
    #[should_panic(expected = "invalid register projection")]
    fn projection_checks_nonrepresentative_cells() {
        let src = Layout::default();
        let dst = Layout {
            read: vec![Some(Old(0)), Some(Old(0))],
            keep: vec![0],
        };
        // Reading cell zero alone would hide the stale second endpoint.
        check_edge(&src, &dst, &[Boundary, Unset], &[Boundary]);
    }
}
