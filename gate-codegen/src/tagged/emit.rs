//! Safe Rust lowering. Both backends use 0 for an unset endpoint and
//! offset + 1 for a present one. After consuming a byte, i already encodes
//! its starting boundary. An EOF operand always uses the full path length.
mod table;
use super::moves::native::{write, TaggedFragment::*};
use super::{moves::render, CheckedGraph, Edge, Graph, Result, Source, FIRST, WIDTH};
use crate::{
    emit::SOURCE_LIMIT,
    plan::{partition, Location},
    Error,
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};

type Loc = Location<WIDTH>;

impl render::Writer for String {
    fn text(&mut self, value: &str) {
        self.push_str(value);
    }

    fn decimal(&mut self, value: usize) {
        write!(self, "{value}").unwrap();
    }
}

// Rust destructuring assignment evaluates the tuple before mutating the
// bank. Omit unchanged cells, never a clear or a copy from another slot.
fn parallel(src: &mut String, op: &[Source]) {
    let mut lhs = String::new();
    let mut rhs = String::new();
    // Distinct old symbols independently check the omitted assignments.
    // All right-hand sides still refer to the same pre-edge bank.
    let mut result: Vec<_> = (0..op.len()).map(Source::Old).collect();
    super::moves::lower(op, &mut |j, v| {
        render::assignment(&mut lhs, &mut rhs, j, v);
        result[j] = v;
    });
    assert_eq!(result, op);
    if !lhs.is_empty() {
        writeln!(src, "({lhs})=({rhs});").unwrap();
    }
}

fn edge(graph: &Graph, loc: &Loc, b: usize) -> Edge {
    Edge {
        to: loc.next[b],
        op: graph.rows[loc.base].edges[b].op,
    }
}

// Inline the same single-entry chains as the plain generator. Only a loop,
// shared row or depth boundary needs another pass through the dispatcher.
struct Native<'a> {
    graph: &'a Graph,
    locs: &'a [Loc],
    ids: &'a [usize],
    shared: Vec<bool>,
    pending: BTreeSet<usize>,
    base: usize,
}

impl Native<'_> {
    fn block(&mut self, src: &mut String, i: usize, depth: usize) -> Result<()> {
        let graph = self.graph;
        let loc = &self.locs[i];
        if src.len() - self.base > SOURCE_LIMIT {
            return Err(Error::NativeTooLarge {
                states: self.locs.iter().filter(|l| !l.table).count(),
                limit: SOURCE_LIMIT,
            });
        }
        let result = &graph.rows[loc.base].finish;
        if graph.terminal(loc.base) {
            write(src, Return(result));
            return Ok(());
        }
        // A self-edge returns to this byte decision after its transfer.
        // Keep it local, even when the transfer changes the captures.
        let loops = loc.next.contains(&i);
        write(src, Test(loops, result));
        let mut groups = BTreeMap::<Edge, Vec<usize>>::new();
        for b in 0..WIDTH {
            groups
                .entry(edge(graph, loc, b))
                .or_default()
                .push(FIRST + b);
        }
        let fallback = *groups.iter().max_by_key(|(_, v)| v.len()).unwrap().0;
        groups.remove(&fallback);
        let arms: Vec<_> = groups.into_iter().collect();
        if !crate::selectors::ranges::check_groups(
            FIRST,
            WIDTH,
            arms.len(),
            |a| &arms[a].1,
            |a, k| arms[a].0 == edge(graph, loc, k),
            |k| fallback == edge(graph, loc, k),
        ) {
            return Err(Error::Invalid {
                rule: None,
                message: "invalid tagged native byte groups".into(),
            });
        }
        for (e, keys) in arms.into_iter().chain([(fallback, vec![])]) {
            if keys.is_empty() {
                write(src, Default);
            } else {
                crate::selectors::ranges::lower(src, &keys);
                write(src, Arm);
            }
            parallel(src, &graph.ops[e.op]);
            let target = &self.locs[e.to];
            if e.to == i {
                write(src, Again);
            } else if target.table {
                write(src, Delegate(self.ids[e.to]));
            } else if graph.terminal(target.base) {
                write(src, Return(&graph.rows[target.base].finish));
            } else if self.shared[e.to] || depth >= 12 {
                self.pending.insert(e.to);
                write(src, Jump(e.to));
            } else {
                self.block(src, e.to, depth + 1)?;
            }
            write(src, Close);
        }
        write(src, Close);
        if loops {
            write(src, Close);
        }
        Ok(())
    }
}

pub(super) fn render(graph: &CheckedGraph, hints: &[&str]) -> Result<String> {
    let locs = partition::<WIDTH>(hints, FIRST, |s, b| graph.rows[s].edges[b].to)?;
    if !super::moves::graph::check_partition(
        &graph.rows,
        locs.len(),
        |i| locs[i].base,
        |i| locs[i].table,
        |i, k| locs[i].next[k],
    ) {
        return Err(Error::Invalid {
            rule: None,
            message: "invalid tagged prefix partition".into(),
        });
    }
    let Some(bank) = super::moves::graph::max_count(&graph.rows) else {
        return Err(Error::Invalid {
            rule: None,
            message: "empty tagged automaton graph".into(),
        });
    };
    let mut src = String::new();
    let ids = table::emit(graph, &locs, bank, &mut src)?;
    let base = src.len();
    write(&mut src, Bank(bank));
    if locs[0].table {
        write(&mut src, Direct(ids[0]));
        return Ok(src);
    }
    write(&mut src, Start);
    let mut shared = vec![false; locs.len()];
    let mut seen = vec![false; locs.len()];
    shared[0] = true;
    for loc in locs.iter().filter(|l| !l.table) {
        let mut edges = (0..WIDTH).map(|b| edge(graph, loc, b)).collect::<Vec<_>>();
        edges.sort_unstable();
        edges.dedup();
        for e in edges {
            shared[e.to] |= seen[e.to];
            seen[e.to] = true;
        }
    }
    let mut native = Native {
        graph,
        locs: &locs,
        ids: &ids,
        shared,
        pending: BTreeSet::from([0]),
        base,
    };
    let mut emitted = BTreeSet::new();
    while let Some(i) = native.pending.pop_first() {
        if emitted.insert(i) {
            write(&mut src, Label(i));
            native.block(&mut src, i, 0)?;
            write(&mut src, Close);
        }
    }
    write(&mut src, End);
    if src.len() - base > SOURCE_LIMIT {
        return Err(Error::NativeTooLarge {
            states: locs.iter().filter(|l| !l.table).count(),
            limit: SOURCE_LIMIT,
        });
    }
    Ok(src)
}
