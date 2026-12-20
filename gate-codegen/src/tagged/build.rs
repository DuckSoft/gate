use super::{
    limit, live as propagation,
    search::{Frontier, Tracker},
    Budget, Edge, Error, Finish, Graph, Programs, Result, Row, Rule, State, Template, FIRST,
    MAX_STATES, WIDTH,
};
use std::{collections::HashMap, sync::Arc};

impl propagation::Budget for Budget {
    type Error = Error;

    fn visit(&mut self, degree: usize) -> Result<()> {
        self.reserve(size_of::<usize>())?;
        self.spend(1 + degree)
    }
}

// Reverse reachability computes the least fixed point of the set of
// capture-using winners over all suffixes. On a forward edge it only shrinks.
fn live(dfa: &[State], plans: &[Option<Template>], budget: &mut Budget) -> Result<Vec<Vec<usize>>> {
    let mut pred = vec![Vec::new(); dfa.len()];
    let mut ends = vec![Vec::new(); plans.len()];
    for (i, q) in dfa.iter().enumerate() {
        let mut dest = q.next[FIRST..FIRST + WIDTH].to_vec();
        dest.sort_unstable();
        dest.dedup();
        budget.reserve(dest.len() * size_of::<usize>())?;
        propagation::index(&mut pred, &mut ends, i, q.winner, &dest);
    }
    let mut sets = vec![Vec::new(); dfa.len()];
    for (id, seeds) in ends.into_iter().enumerate() {
        if !crate::plans::uses_groups(&plans[id]) {
            continue;
        }
        propagation::propagate(&pred, &mut sets, id, &seeds, budget)?;
    }
    if !propagation::check_live(
        &sets,
        plans.len(),
        |q| dfa[q].winner,
        |r| crate::plans::uses_groups(&plans[r]),
        |q, k| dfa[q].next[FIRST + k],
    ) {
        return Err(Error::Invalid {
            rule: None,
            message: "invalid capture liveness sets".into(),
        });
    }
    Ok(sets)
}

#[derive(PartialEq, Eq, Hash)]
struct Key {
    q: usize,
    start: bool,
    // Indexed by the live pattern list of q.
    searches: Vec<Frontier>,
}

/// Register rewrites preserve row numbering. Keep the route projection
/// until control reduction, then discard it before backend partitioning.
pub(super) struct Raw {
    pub graph: Graph,
    pub route: Vec<usize>,
}

/// A pre-optimization tagged graph validated by `moves::graph::check`,
/// paired with its checked projection to the plain recognition DFA.
pub(super) struct CheckedRaw {
    pub graph: super::CheckedGraph,
    pub route: Vec<usize>,
}

impl Raw {
    pub fn verify(self, plans: &[Option<Template>]) -> Result<CheckedRaw> {
        Ok(CheckedRaw {
            graph: self.graph.verify(plans)?,
            route: self.route,
        })
    }
}

// Project away register programs only when comparing the route decision.
// The tagged control quotient compares the full programs and EOF operands.
impl crate::simulation::Compare<State> for Row {
    const WIDTH: usize = WIDTH;

    fn same_finish(&self, other: &State) -> bool {
        self.finish.winner == other.winner
    }

    fn source(&self, column: usize) -> (usize, usize) {
        (self.edges[column].to, 0)
    }

    fn target(other: &State, column: usize) -> (usize, usize) {
        (other.next[FIRST + column], 0)
    }
}

pub(super) fn machine(
    dfa: &[State],
    rules: &[Rule<'_>],
    plans: &[Option<Template>],
    budget: &mut Budget,
) -> Result<Option<Raw>> {
    let live = live(dfa, plans, budget)?;
    if live[0].is_empty() {
        return Ok(None);
    }
    let mut trackers = HashMap::new();
    let mut memory = 0;
    for &r in &live[0] {
        let tracker = Tracker::new(r, rules[r].path, plans[r].as_ref().unwrap())?;
        memory += tracker.memory_usage();
        if memory > 64 << 20 {
            return Err(limit("retained capture NFA bytes", 64 << 20));
        }
        trackers.insert(r, tracker);
    }
    let root = Arc::new(Key {
        q: 0,
        start: true,
        searches: vec![Frontier::default(); live[0].len()],
    });
    let mut keys = vec![root.clone()];
    let mut ids = HashMap::from([(root, 0)]);
    let mut rows = vec![];
    let mut programs = Programs::default();
    while rows.len() < keys.len() {
        let key = keys[rows.len()].clone();
        let q = &dfa[key.q];
        let mut count = 0;
        let mut finish = Finish {
            winner: q.winner,
            values: vec![],
        };
        let mut bases = Vec::new();
        for (&r, search) in live[key.q].iter().zip(&key.searches) {
            let t = &trackers[&r];
            bases.push(count);
            if q.winner == Some(r as u32) {
                let (end, values) = t.advance(search, count, key.start, None, budget)?;
                if !end.saved {
                    return Err(Error::Invalid {
                        rule: Some(r),
                        message: "capture search disagrees with the route DFA at EOF".into(),
                    });
                }
                finish.values = values;
            }
            count += t.cells(search);
        }
        let mut edges = [Edge::default(); WIDTH];
        let mut byte = FIRST;
        while byte < FIRST + WIDTH {
            let next = q.next[byte];
            // Closure order, tag writes and fallback priority are independent
            // of the byte. Intersect the constant intervals of every visited
            // consuming instruction, then require the same route successor.
            let mut bytes = byte as u8..(FIRST + WIDTH) as u8;
            let mut searches = Vec::with_capacity(live[next].len());
            let mut transfer = Vec::new();
            let mut i = 0;
            budget.spend(1 + live[key.q].len())?;
            for &r in &live[next] {
                i = propagation::seek(&live[key.q], i, r);
                let (f, values) = trackers[&r].advance(
                    &key.searches[i],
                    bases[i],
                    key.start,
                    Some(&mut bytes),
                    budget,
                )?;
                if (transfer.len() + values.len()) * size_of::<super::Source>() > 32 << 20 {
                    return Err(limit("tagged transition bytes", 32 << 20));
                }
                searches.push(f);
                transfer.extend(values);
            }
            let dst = Key {
                q: next,
                start: false,
                searches,
            };
            let op = programs.intern(transfer, budget)?;
            let to = if let Some(&id) = ids.get(&dst) {
                id
            } else {
                let id = keys.len();
                if id >= MAX_STATES {
                    return Err(limit("tagged DFA states", MAX_STATES));
                }
                budget.reserve(
                    size_of::<Row>() * 2
                        + dst.searches.len() * size_of::<Frontier>()
                        + dst
                            .searches
                            .iter()
                            .map(|s| size_of_val(s.pending.as_slice()))
                            .sum::<usize>(),
                )?;
                let dst = Arc::new(dst);
                keys.push(dst.clone());
                ids.insert(dst, id);
                id
            };
            let end = super::interval::route_end(&bytes, &q.next);
            edges[byte - FIRST..end - FIRST].fill(Edge { to, op });
            byte = end;
        }
        rows.push(Row {
            count,
            finish,
            edges,
        });
    }
    // Check the route projection, including all byte columns before grouping.
    let route: Vec<_> = keys.iter().map(|key| key.q).collect();
    if !crate::simulation::check(&rows, dfa, &route) {
        return Err(Error::Invalid {
            rule: None,
            message: "invalid projection from tagged to plain routes".into(),
        });
    }
    Ok(Some(Raw {
        graph: Graph {
            rows,
            ops: programs.data,
        },
        route,
    }))
}
