use super::{
    build::CheckedRaw, control, graph, limit, sharing, Budget, CheckedGraph, Error, Finish, Graph,
    Programs, Result, Row, Source, Template, MAX_REGISTERS,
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

fn project(graph: &Graph, layout: &[Layout], budget: &mut Budget) -> Result<Option<Graph>> {
    let mut programs = Programs::default();
    let mut rows = Vec::with_capacity(graph.rows.len());
    for (i, row) in graph.rows.iter().enumerate() {
        let src = &layout[i];
        let mut finish_values = Vec::with_capacity(row.finish.values.len());
        for &x in &row.finish.values {
            let Some(renamed) = super::moves::rename(&src.read, x) else {
                return Ok(None);
            };
            finish_values.push(renamed);
        }
        let finish = Finish {
            winner: row.finish.winner,
            values: finish_values,
        };
        let mut edges = row.edges;
        for e in &mut edges {
            let old = &graph.ops[e.op];
            let dst = &layout[e.to];
            budget.spend(old.len() + dst.keep.len())?;
            let mut values = Vec::with_capacity(dst.keep.len());
            for &k in &dst.keep {
                let Some(renamed) = super::moves::rename(&src.read, old[k]) else {
                    return Ok(None);
                };
                values.push(renamed);
            }
            e.op = programs.intern(values, budget)?;
        }
        rows.push(Row {
            count: src.keep.len(),
            finish,
            edges,
        });
    }
    let candidate = Graph {
        rows,
        ops: programs.data,
    };
    // Validate the whole register projection (root layout, winners, EOF
    // operands, targets, and every cell on every column) with the extracted
    // panic-free validator `moves::graph::check_projection`.
    let ok = graph::check_projection(
        &graph.rows,
        &candidate.rows,
        |q| &layout[q].read,
        |id| &graph.ops[id],
        |id| &candidate.ops[id],
    );
    Ok(ok.then_some(candidate))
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
    project(&graph, &layouts, budget)?.ok_or_else(|| Error::Invalid {
        rule: None,
        message: "invalid register compaction projection".into(),
    })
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
    // Optional pass (`applyOptional`): if validation fails, return `None` so
    // `reduce` retains the already-validated `compacted` machine.
    project(graph, &layouts, trial)
}

pub(super) fn reduce(
    raw: CheckedRaw,
    plans: &[Option<Template>],
    budget: &mut Budget,
) -> Result<CheckedGraph> {
    let compacted = compact(raw.graph.into_inner(), budget)?;
    let shared = budget
        .optional(|trial| share(&compacted, trial))?
        .flatten()
        .unwrap_or(compacted);
    if shared.rows.iter().any(|r| r.count > MAX_REGISTERS) {
        return Err(limit("live capture registers", MAX_REGISTERS));
    }
    control::reduce(shared, raw.route, budget)?.verify(plans)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tagged::{Edge, WIDTH};
    use Source::*;

    #[test]
    fn projection_rejects_nonrepresentative_cells_and_bad_whole_graphs() {
        let src = Layout::default();
        let dst = Layout {
            read: vec![Some(Old(0)), Some(Old(0))],
            keep: vec![0],
        };
        // Reading cell zero alone would hide the stale second endpoint.
        assert!(!super::super::moves::projection(
            &src.read,
            &dst.read,
            &[Boundary, Unset],
            &[Boundary],
        ));

        let row = |count, winner, values, to, op| Row {
            count,
            finish: Finish { winner, values },
            edges: [Edge { to, op }; WIDTH],
        };
        let old_rows = vec![
            row(0, None, vec![], 1, 0),
            row(2, Some(0), vec![Old(0), Old(1)], 1, 1),
        ];
        let new_rows = vec![
            row(0, None, vec![], 1, 0),
            row(1, Some(0), vec![Old(0), Old(0)], 1, 1),
        ];
        let layouts: [Vec<Option<Source>>; 2] = [vec![], vec![Some(Old(0)), Some(Old(0))]];
        let old_ops: [Vec<Source>; 2] = [vec![Boundary, Boundary], vec![Old(0), Old(1)]];
        let new_ops: [Vec<Source>; 2] = [vec![Boundary], vec![Old(0)]];

        // Valid whole-graph projection passes.
        assert!(graph::check_projection(
            &old_rows,
            &new_rows,
            |q| &layouts[q],
            |id| &old_ops[id],
            |id| &new_ops[id],
        ));

        // Bad initial layout (Boundary in row 0) is rejected.
        let bad_init = [vec![Some(Boundary)], layouts[1].clone()];
        assert!(!graph::check_projection(
            &old_rows,
            &new_rows,
            |q| &bad_init[q],
            |id| &old_ops[id],
            |id| &new_ops[id],
        ));

        // Mismatched winner is rejected.
        let mut bad_winner = new_rows.clone();
        bad_winner[1].finish.winner = Some(1);
        assert!(!graph::check_projection(
            &old_rows,
            &bad_winner,
            |q| &layouts[q],
            |id| &old_ops[id],
            |id| &new_ops[id],
        ));

        // Corrupted EOF capture operand is rejected.
        let mut bad_finish = new_rows.clone();
        bad_finish[1].finish.values[1] = Unset;
        assert!(!graph::check_projection(
            &old_rows,
            &bad_finish,
            |q| &layouts[q],
            |id| &old_ops[id],
            |id| &new_ops[id],
        ));

        // Non-representative cell mismatch on an edge is rejected without panicking.
        let bad_old_ops: [Vec<Source>; 2] = [vec![Boundary, Unset], vec![Old(0), Old(1)]];
        assert!(!graph::check_projection(
            &old_rows,
            &new_rows,
            |q| &layouts[q],
            |id| &bad_old_ops[id],
            |id| &new_ops[id],
        ));
    }
}
