//! Read-only view of the pre-optimization selector. Serializing it is
//! optional and never consumes the production optimization budget.
use super::{CheckedGraph, Graph, Source, Template};
use std::io::{self, Write};

pub struct TaggedReference<'a> {
    pub(super) graph: &'a CheckedGraph,
    pub(super) plans: &'a [Option<Template>],
}

impl TaggedReference<'_> {
    /// Write the original capture arities and every byte transition.
    pub fn write_json(&self, out: impl Write) -> io::Result<()> {
        let groups: Vec<_> = self
            .plans
            .iter()
            .map(|t| t.as_ref().map_or(0, |p| p.groups.len()))
            .collect();
        write_graph(out, self.graph, &groups)
    }
}

// -2 is the current boundary, -1 is absent and i >= 0 is an old cell.
fn operands(out: &mut impl Write, values: &[Source]) -> io::Result<()> {
    write!(out, "[")?;
    for (i, x) in values.iter().enumerate() {
        if i > 0 {
            write!(out, ",")?;
        }
        match x {
            Source::Unset => write!(out, "-1")?,
            Source::Boundary => write!(out, "-2")?,
            Source::Old(k) => write!(out, "{k}")?,
        }
    }
    write!(out, "]")
}

pub(super) fn write_graph(mut out: impl Write, graph: &Graph, groups: &[usize]) -> io::Result<()> {
    write!(out, "[{groups:?},[")?;
    for (i, row) in graph.rows.iter().enumerate() {
        if i > 0 {
            write!(out, ",")?;
        }
        let winner = row.finish.winner.map_or(-1, i64::from);
        write!(out, "[{},{winner},", row.count)?;
        operands(&mut out, &row.finish.values)?;
        write!(out, ",[")?;
        for (k, e) in row.edges.iter().enumerate() {
            if k > 0 {
                write!(out, ",")?;
            }
            write!(out, "[{},", e.to)?;
            operands(&mut out, &graph.ops[e.op])?;
            write!(out, "]")?;
        }
        write!(out, "]]")?;
    }
    write!(out, "]]")?;
    out.flush()
}
