//! Every pair of endpoints has six possible observations. Each transfer
//! reads at most one predecessor pair, or just a diagonal when one source
//! is the fresh boundary. Unions at joins are therefore exact.
use super::{Budget, Graph, Result, Source};
use std::collections::VecDeque;

pub(super) const ABSENT: u8 = 1;
const LEFT_MISSING: u8 = 2;
const RIGHT_MISSING: u8 = 4;
pub(super) const LESS: u8 = 8;
pub(super) const EQUAL: u8 = 16;
const GREATER: u8 = 32;

#[derive(Clone)]
pub(super) struct Facts {
    width: usize,
    data: Vec<u8>,
}

impl Facts {
    fn new(width: usize) -> Self {
        Self {
            width,
            data: vec![0; width * width],
        }
    }
    fn diagonal(&self, x: usize, missing: u8, present: u8) -> u8 {
        let d = self.data[x * self.width + x];
        (if d & ABSENT != 0 { missing } else { 0 }) | (if d & EQUAL != 0 { present } else { 0 })
    }
    pub fn read(&self, x: Source, y: Source) -> u8 {
        use Source::*;
        match (x, y) {
            (Unset, Unset) => ABSENT,
            (Boundary, Boundary) => EQUAL,
            (Old(i), Old(j)) => self.data[i * self.width + j],
            (Old(i), Unset) => self.diagonal(i, ABSENT, RIGHT_MISSING),
            (Unset, Old(j)) => self.diagonal(j, ABSENT, LEFT_MISSING),
            (Old(i), Boundary) => self.diagonal(i, LEFT_MISSING, LESS),
            (Boundary, Old(j)) => self.diagonal(j, RIGHT_MISSING, GREATER),
            (Boundary, Unset) => RIGHT_MISSING,
            (Unset, Boundary) => LEFT_MISSING,
        }
    }
    fn join(&mut self, prev: &Self, op: &[Source]) -> bool {
        let mut changed = false;
        for (x, &a) in op.iter().enumerate() {
            for (y, &b) in op.iter().enumerate() {
                let index = x * self.width + y;
                let new = prev.read(a, b);
                changed |= new & !self.data[index] != 0;
                self.data[index] |= new;
            }
        }
        changed
    }
}

// A fresh worklist entry is necessary even for a zero-register row.
pub(super) fn analyze(graph: &Graph, budget: &mut Budget) -> Result<Vec<Facts>> {
    let mut facts = vec![];
    for row in &graph.rows {
        budget.reserve(row.count.saturating_mul(row.count))?;
        facts.push(Facts::new(row.count));
    }
    let mut todo = VecDeque::from([0]);
    let mut reached = vec![false; facts.len()];
    let mut queued = reached.clone();
    reached[0] = true;
    while let Some(s) = todo.pop_front() {
        queued[s] = false;
        let prev = facts[s].clone();
        let mut edges = graph.rows[s].edges;
        edges.sort_unstable();
        let mut last = None;
        for edge in edges {
            if last == Some(edge) {
                continue;
            }
            last = Some(edge);
            let op = &graph.ops[edge.op];
            budget.spend(1 + op.len() * op.len())?;
            let dest = edge.to;
            let changed = facts[dest].join(&prev, op);
            if (!reached[dest] || changed) && !queued[dest] {
                queued[dest] = true;
                todo.push_back(dest);
            }
            reached[dest] = true;
        }
    }
    assert!(reached.into_iter().all(|r| r));
    Ok(facts)
}
