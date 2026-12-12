//! Bounded CI translation validation, for every input length. Check one rule
//! at a time, including rules the compiled selector never chooses. This uses
//! the unanchored NFA entry and a sticky accepting PC, independently of the
//! compiler's explicit starts and saved-match field.
use super::*;
use crate::{encode, Kind};
use regex_automata::{
    nfa::thompson::{State as Inst, NFA},
    util::{look::Look, primitives::StateID},
    PatternID,
};
use std::collections::{HashSet, VecDeque};

struct Search {
    graph: NFA,
    slots: Vec<usize>,
}

impl Search {
    fn new(pattern: &str, groups: &[usize]) -> Self {
        let graph = NFA::new(pattern).unwrap();
        let slots = groups
            .iter()
            .flat_map(|&i| {
                let (a, b) = graph.group_info().slots(PatternID::ZERO, i).unwrap();
                [a, b]
            })
            .collect();
        Self { graph, slots }
    }

    fn advance(
        &self,
        pcs: &[StateID],
        base: usize,
        start: bool,
        b: Option<u8>,
    ) -> (Vec<StateID>, Vec<Source>) {
        let width = self.slots.len();
        let mut work = VecDeque::new();
        if start {
            work.push_back((self.graph.start_unanchored(), vec![Source::Unset; width]));
        } else {
            for (i, &pc) in pcs.iter().enumerate() {
                let first = base + i * width;
                work.push_back((pc, (first..first + width).map(Source::Old).collect()));
            }
        }
        let mut seen = HashSet::new();
        let mut next = vec![];
        let mut values = vec![];
        while let Some((pc, mut v)) = work.pop_front() {
            if !seen.insert(pc) {
                continue;
            }
            let target = match self.graph.state(pc) {
                Inst::Fail => continue,
                Inst::Match { .. } => {
                    next.push(pc);
                    values.extend(v);
                    break;
                }
                Inst::Union { alternates } => {
                    for &a in alternates.iter().rev() {
                        work.push_front((a, v.clone()));
                    }
                    continue;
                }
                Inst::BinaryUnion { alt1, alt2 } => {
                    work.push_front((*alt2, v.clone()));
                    work.push_front((*alt1, v));
                    continue;
                }
                Inst::Look { look, next } => {
                    let yes = match look {
                        Look::Start | Look::StartLF | Look::StartCRLF => start,
                        Look::End | Look::EndLF | Look::EndCRLF => b.is_none(),
                        _ => panic!("unsupported assertion"),
                    };
                    if yes {
                        work.push_front((*next, v));
                    }
                    continue;
                }
                Inst::Capture { slot, next, .. } => {
                    if let Some(k) = self.slots.iter().position(|&j| j == slot.as_usize()) {
                        v[k] = Source::Boundary;
                    }
                    work.push_front((*next, v));
                    continue;
                }
                Inst::ByteRange { trans } => {
                    b.filter(|&b| trans.matches_byte(b)).map(|_| trans.next)
                }
                Inst::Sparse(ts) => b.and_then(|b| ts.matches_byte(b)),
                Inst::Dense(ts) => b.and_then(|b| ts.matches_byte(b)),
            };
            if let Some(dest) = target {
                next.push(dest);
                values.extend(v);
            }
        }
        (next, values)
    }
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
struct Pair {
    row: usize,
    start: bool,
    main: Vec<StateID>,
    exclude: Vec<StateID>,
}

fn rank(rules: &[Rule<'_>], id: usize) -> (u8, usize, usize) {
    let r = &rules[id];
    match r.kind {
        Kind::Exact => (0, 0, id),
        Kind::Regex => (1, 0, id),
        Kind::Prefix => (2, usize::MAX - encode(r.path).len(), id),
    }
}

// Pull two disagreeing observables back through the product. At the first
// fresh-vs-old discrepancy every prefix reaching this edge is a witness.
fn witness(g: &Graph, paths: &[String], s: usize, x: Source, y: Source) -> String {
    let mut work = VecDeque::from([(s, x, y, String::new())]);
    let mut seen = HashSet::new();
    while let Some((dest, a, b, suffix)) = work.pop_front() {
        if a == b || !seen.insert((dest, a, b)) {
            continue;
        }
        if a == Source::Boundary || b == Source::Boundary {
            return format!("{}{suffix}", paths[dest]);
        }
        for (src, row) in g.rows.iter().enumerate() {
            for (k, e) in row.edges.iter().enumerate().filter(|(_, e)| e.to == dest) {
                let pull = |v| match v {
                    Source::Old(j) => g.ops[e.op][j],
                    other => other,
                };
                let c = char::from((FIRST + k) as u8);
                work.push_back((src, pull(a), pull(b), format!("{c}{suffix}")));
            }
        }
    }
    panic!("failed to reconstruct a mismatch")
}

pub(super) fn check(
    g: &Graph,
    rules: &[Rule<'_>],
    plans: &[Option<Template>],
) -> std::result::Result<(), String> {
    for (r, rule) in rules.iter().enumerate() {
        let pat = match rule.kind {
            Kind::Regex => rule.path.to_string(),
            Kind::Exact => format!(r"\A{}\z", regex::escape(&encode(rule.path))),
            Kind::Prefix => {
                let suffix = if rule.path.ends_with('/') {
                    ""
                } else {
                    r"(?:/|\z)"
                };
                format!(r"\A{}{suffix}", regex::escape(&encode(rule.path)))
            }
        };
        let groups = plans[r].as_ref().map_or(&[][..], |t| t.groups.as_slice());
        let main = Search::new(&pat, groups);
        let excluded = (!rule.exclude.is_empty()).then(|| {
            let choices = rule
                .exclude
                .iter()
                .map(|s| regex::escape(&encode(s)))
                .collect::<Vec<_>>()
                .join("|");
            Search::new(&format!(r"\A(?:{choices})"), &[])
        });
        let mut budget = Budget::new();
        let root = Pair {
            row: 0,
            start: true,
            main: vec![],
            exclude: vec![],
        };
        let mut keys = vec![root.clone()];
        let mut ids = HashMap::from([(root, 0)]);
        let mut paths = vec![String::new()];
        let mut rows = vec![];
        let mut programs = Programs::default();
        let mut obligations = vec![];
        while rows.len() < keys.len() {
            let i = rows.len();
            let key = keys[i].clone();
            let candidate = &g.rows[key.row];
            let base = candidate.count;
            let exclusion = |b| {
                excluded
                    .as_ref()
                    .map_or_else(Vec::new, |e| e.advance(&key.exclude, 0, key.start, b).0)
            };
            let (accept, values) = main.advance(&key.main, base, key.start, None);
            let eligible = !accept.is_empty() && exclusion(None).is_empty();
            let chosen = candidate.finish.winner.map(|id| id as usize);
            if chosen.is_some_and(|id| id >= rules.len())
                || (chosen == Some(r) && !eligible)
                || (eligible && chosen.is_none_or(|id| rank(rules, id) > rank(rules, r)))
            {
                return Err(paths[i].clone());
            }
            if chosen == Some(r) {
                assert_eq!(values.len(), candidate.finish.values.len());
                for (&actual, expected) in candidate.finish.values.iter().zip(values) {
                    obligations.push((i, actual, expected));
                }
            }
            let mut edges = [Edge::default(); WIDTH];
            for (k, edge) in edges.iter_mut().enumerate() {
                let byte = (FIRST + k) as u8;
                let b = Some(byte);
                let ce = candidate.edges[k];
                let (pcs, future) = main.advance(&key.main, base, key.start, b);
                let mut assignments = g.ops[ce.op].to_vec();
                assignments.extend(future);
                let dst = Pair {
                    row: ce.to,
                    start: false,
                    main: pcs,
                    exclude: exclusion(b),
                };
                let to = *ids.entry(dst.clone()).or_insert_with(|| {
                    assert!(keys.len() < 8192, "verification product too large");
                    paths.push(format!("{}{}", paths[i], char::from(byte)));
                    keys.push(dst);
                    keys.len() - 1
                });
                let op = programs.intern(assignments, &mut budget).unwrap();
                *edge = Edge { to, op };
            }
            rows.push(Row {
                count: base + key.main.len() * main.slots.len(),
                finish: Finish {
                    winner: None,
                    values: vec![],
                },
                edges,
            });
        }
        let product = Graph {
            rows,
            ops: programs.data,
        };
        let facts = relations::analyze(&product, &mut budget).unwrap();
        for (i, x, y) in obligations {
            if facts[i].read(x, y) & !(relations::EQUAL | relations::ABSENT) != 0 {
                return Err(witness(&product, &paths, i, x, y));
            }
        }
    }
    Ok(())
}
