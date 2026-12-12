//! Single-pass selectors. Control is the ordered list of pending instructions,
//! never the positions or even the participation of their capture groups.
mod build;
mod control;
mod emit;
mod reduce;
#[cfg(test)]
mod relations;
mod search;
mod sharing;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod verify;

use super::{Error, Result, Rule, State, Template, MAX_STATES};
use std::{collections::HashMap, sync::Arc};

const FIRST: usize = b'!' as usize;
const WIDTH: usize = b'~' as usize - FIRST + 1;
const MAX_REGISTERS: usize = 256;
const MEMORY: usize = 256 << 20;
const WORK: usize = 200_000_000;

fn limit(budget: &'static str, limit: usize) -> Error {
    Error::Automaton { budget, limit }
}

// Account retained payload separately from transient traversal work. Host
// compilation is sequential. Neither limit is a bound on allocator overhead.
struct Budget {
    work: usize,
    bytes: usize,
}

impl Budget {
    fn new() -> Self {
        Self {
            work: WORK,
            bytes: MEMORY,
        }
    }
    // Optional passes borrow a bounded part of the remaining budget. A
    // failed trial owns all provisional data and cannot change its input.
    fn optional<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<Option<T>> {
        let mut trial = Self {
            work: self.work.min(20_000_000),
            bytes: self.bytes.min(32 << 20),
        };
        let (work, bytes) = (trial.work, trial.bytes);
        let result = f(&mut trial);
        self.work -= work - trial.work;
        match result {
            Ok(t) => {
                self.bytes -= bytes - trial.bytes;
                Ok(Some(t))
            }
            Err(Error::Automaton { .. }) => Ok(None),
            Err(e) => Err(e),
        }
    }

    fn spend(&mut self, amount: usize) -> Result<()> {
        self.work = self
            .work
            .checked_sub(amount)
            .ok_or(limit("tagged construction work", WORK))?;
        Ok(())
    }
    fn reserve(&mut self, bytes: usize) -> Result<()> {
        self.bytes = self
            .bytes
            .checked_sub(bytes)
            .ok_or(limit("tagged compiler bytes", MEMORY))?;
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Source {
    Unset,
    Old(usize),
    // On a consuming edge the boundary is before the byte. At EOF it
    // denotes the full input length, including after an early return.
    Boundary,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
struct Edge {
    to: usize,
    op: usize,
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
struct Finish {
    winner: Option<u32>,
    values: Vec<Source>,
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
struct Row {
    count: usize,
    finish: Finish,
    edges: [Edge; WIDTH],
}

#[derive(Default)]
struct Programs {
    data: Vec<Arc<[Source]>>,
    ids: HashMap<Arc<[Source]>, usize>,
}

impl Programs {
    fn intern(&mut self, values: Vec<Source>, budget: &mut Budget) -> Result<usize> {
        budget.spend(1 + values.len())?;
        if let Some(&id) = self.ids.get(values.as_slice()) {
            return Ok(id);
        }
        budget.reserve(96 + size_of_val(values.as_slice()))?;
        let id = self.data.len();
        let op: Arc<[Source]> = values.into();
        self.ids.insert(op.clone(), id);
        self.data.push(op);
        Ok(id)
    }
}

struct Graph {
    rows: Vec<Row>,
    ops: Vec<Arc<[Source]>>,
}

// Copying a prefix is also a no-op. The destination arity determines
// which cells are readable, so a dropped tail is always unobservable.
fn identity(op: &[Source]) -> bool {
    op.iter().enumerate().all(|(j, &x)| x == Source::Old(j))
}

impl Graph {
    fn check(&self, plans: &[Option<Template>]) {
        assert_eq!(self.rows[0].count, 0);
        for row in &self.rows {
            let valid = |v: &Source| !matches!(v, Source::Old(i) if *i >= row.count);
            let groups = row
                .finish
                .winner
                .and_then(|id| plans[id as usize].as_ref())
                .map_or(0, |t| t.groups.len());
            assert_eq!(row.finish.values.len(), 2 * groups);
            assert!(row.finish.values.iter().all(valid));
            for e in row.edges {
                let op = &self.ops[e.op];
                assert_eq!(op.len(), self.rows[e.to].count);
                assert!(op.iter().all(valid));
            }
        }
    }

    fn terminal(&self, s: usize) -> bool {
        self.rows[s]
            .edges
            .iter()
            .all(|e| e.to == s && identity(&self.ops[e.op]))
    }
}

pub(super) fn compile(
    dfa: &[State],
    rules: &[Rule<'_>],
    plans: &[Option<Template>],
    hints: &[&str],
) -> Result<Option<String>> {
    if !plans.iter().flatten().any(|t| !t.groups.is_empty()) {
        return Ok(None);
    }
    let mut budget = Budget::new();
    let Some(raw) = build::machine(dfa, rules, plans, &mut budget)? else {
        return Ok(None);
    };
    raw.graph.check(plans);
    let graph = reduce::reduce(raw, &mut budget)?;
    graph.check(plans);
    emit::render(&graph, hints).map(Some)
}
