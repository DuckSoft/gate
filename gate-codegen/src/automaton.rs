//! Thompson NFA followed by subset construction. A state's output is the
//! route that wins if the request path ends at this boundary.
use super::closure::{
    accepts_byte, bit, closure, literal_edges, next_epoch, targets, transitions, Edge,
};
use super::priority::{winner, Predicate};
use super::pruning::{dominator, retain, summarize, Activity, Owner, Part};
use super::regex_ir::CoreExpr;
use super::thompson;
use super::{encode, Error, Kind, Result, Rule, State, ALPHABET, MAX_STATES};
use std::collections::{BTreeMap, BTreeSet, HashMap};
type Id = usize;

pub(super) const NFA_NODES: usize = 262_144;
pub(super) const NFA_EDGES: usize = 1_048_576;
pub(super) const SUBSET_WORK: usize = 200_000_000;
pub(super) const MINIMIZE_WORK: usize = 200_000_000;

pub(super) struct Nfa {
    remaining: usize,
    edges: Vec<Vec<(Edge, Id)>>,
    owner: Vec<Owner>,
    // Predicates in priority order. A lower index wins.
    tags: Vec<Predicate>,
    trie: Option<Id>,
    children: HashMap<(Id, u8), Id>,
    current: Owner,
    rule: usize,
    prune: bool,
}

// Reusable visit marks keep closures proportional to the active set rather
// than to the whole NFA.
struct Marks {
    seen: Vec<u32>,
    epoch: u32,
}

impl thompson::Sink for Nfa {
    type Error = Error;

    fn fresh(&mut self) -> Result<Id> {
        self.node()
    }

    fn epsilon(&mut self, a: Id, b: Id) -> Result<()> {
        self.edge(a, Edge::Always, b)
    }
}

impl thompson::Builder<CoreExpr> for Nfa {
    fn body(&mut self, expr: &CoreExpr, a: Id, b: Id) -> Result<()> {
        self.emit(expr, a, b)
    }
}

impl Nfa {
    pub fn new(prune: bool) -> Self {
        Self {
            edges: vec![vec![(Edge::Bytes(u128::MAX), 0)]],
            owner: vec![None],
            remaining: NFA_EDGES,
            tags: Vec::new(),
            trie: None,
            children: HashMap::new(),
            current: None,
            rule: 0,
            prune,
        }
    }

    /// Add rules in priority order. `id` is the rule's index in the caller's slice.
    pub fn add(&mut self, id: u32, rule: &Rule<'_>) -> Result<()> {
        let tag = self.tags.len();
        self.rule = id as usize;
        self.current = Some((tag, Part::Main));
        let accept = match rule.kind {
            Kind::Regex => self.predicate(rule.path)?,
            Kind::Exact | Kind::Prefix => self.literal(rule)?,
        };
        self.current = Some((tag, Part::Exclusion));
        let exclusions: Vec<Id> = rule
            .exclude
            .iter()
            .map(|s| self.predicate(&format!(r"\A{}", regex_syntax::escape(&encode(s)))))
            .collect::<Result<_>>()?;
        self.current = None;
        super::pruning::label(&mut self.owner, tag, accept, &exclusions);
        self.tags.push(Predicate {
            id,
            accept,
            exclusions,
        });
        Ok(())
    }

    // Literal locations share one anchored byte trie. Only the accept node
    // belongs to the rule, so common prefixes cost one node and one edge.
    fn literal(&mut self, rule: &Rule<'_>) -> Result<Id> {
        let path = encode(rule.path);
        if !path.starts_with('/') {
            return Err(Error::Invalid {
                rule: Some(self.rule),
                message: format!("location {:?} must start with /", rule.path),
            });
        }
        let owner = self.current.take();
        let root = match self.trie {
            Some(root) => root,
            None => {
                let root = self.node()?;
                self.edge(0, Edge::Start, root)?;
                self.trie = Some(root);
                root
            }
        };
        let mut at = root;
        for &b in path.as_bytes() {
            at = match self.children.get(&(at, b)) {
                Some(&child) => child,
                None => {
                    let child = self.node()?;
                    self.edge(at, Edge::Bytes(bit(b)), child)?;
                    self.children.insert((at, b), child);
                    child
                }
            };
        }
        self.current = owner;
        let accept = self.node()?;
        self.edge(accept, Edge::Bytes(!0), accept)?;
        let (end, separator) = literal_edges(rule.kind == Kind::Prefix, path.ends_with('/'));
        self.edge(at, end, accept)?;
        if let Some(edge) = separator {
            self.edge(at, edge, accept)?;
        }
        Ok(accept)
    }

    fn node(&mut self) -> Result<Id> {
        if self.edges.len() >= NFA_NODES {
            return Err(Error::Automaton {
                budget: "NFA nodes",
                limit: NFA_NODES,
            });
        }
        Ok(super::closure::new_node(
            &mut self.edges,
            &mut self.owner,
            self.current,
        ))
    }

    fn edge(&mut self, a: Id, e: Edge, b: Id) -> Result<()> {
        self.remaining = self.remaining.checked_sub(1).ok_or(Error::Automaton {
            budget: "NFA edges",
            limit: NFA_EDGES,
        })?;
        super::closure::insert(&mut self.edges, a, e, b);
        Ok(())
    }

    fn emit(&mut self, e: &CoreExpr, from: Id, to: Id) -> Result<()> {
        use Edge::*;
        match e {
            CoreExpr::Empty => self.edge(from, Always, to)?,
            CoreExpr::Fail => self.edge(from, Bytes(0), to)?,
            CoreExpr::Class(mask) => self.edge(from, Bytes(*mask), to)?,
            CoreExpr::Start => self.edge(from, Start, to)?,
            CoreExpr::End => self.edge(from, End, to)?,
            CoreExpr::Capture(_, sub) => self.emit(sub, from, to)?,
            CoreExpr::Concat(a, b) => {
                let mid = self.node()?;
                self.emit(a, from, mid)?;
                self.emit(b, mid, to)?;
            }
            CoreExpr::Alt(a, b) => {
                self.emit(a, from, to)?;
                self.emit(b, from, to)?;
            }
            CoreExpr::Repeat(sub, min, max, _) => {
                if let Some(hi) = *max {
                    if hi < *min {
                        return self.edge(from, Bytes(0), to);
                    }
                }
                thompson::repeat(self, sub.as_ref(), from, to, *min, *max)?;
            }
        }
        Ok(())
    }

    fn predicate(&mut self, s: &str) -> Result<Id> {
        let end = self.node()?;
        let parsed = super::hir::parse(self.rule, s)?;
        self.emit(&parsed.expr, 0, end)?;
        // Once this expression has matched, longer strings also match unless an EOI assertion was required.
        self.edge(end, Edge::Bytes(!0), end)?;
        Ok(end)
    }

    fn closure(&self, marks: &mut Marks, nodes: &[Id], start: bool, end: bool) -> Result<Vec<Id>> {
        marks.epoch = next_epoch(&mut marks.seen, marks.epoch);
        let raw = closure(&self.edges, &mut marks.seen, marks.epoch, nodes, start, end);
        let mut out = raw.clone();
        out.sort_unstable();
        if !super::priority::check_sorted_set(&raw, &out) {
            return Err(Error::Invalid {
                rule: None,
                message: "invalid NFA closure sort".into(),
            });
        }
        Ok(out)
    }

    // Accept and exclusion-accept nodes loop on every byte, so once one of
    // them is active it stays active. If a rule has matched, cannot be
    // excluded any more and outranks other rules, those rules can never win.
    // Dropping their nodes keeps the subsets close to the minimal machine.
    fn prune(&self, set: Vec<Id>) -> Vec<Id> {
        if !self.prune {
            return set;
        }
        let mut states = vec![Activity::default(); self.tags.len()];
        summarize(&self.owner, &set, &mut states);
        let cut = dominator(&states);
        set.into_iter()
            .filter(|&v| retain(self.owner[v], &states, cut))
            .collect()
    }

    pub fn determinize(&self) -> Result<Vec<State>> {
        if !super::closure::check_roles(
            &self.edges,
            |u| self.owner[u].is_none(),
            |u, v| matches!((self.owner[u], self.owner[v]), (Some((a, _)), Some((b, _))) if a == b),
            |u| matches!(self.owner[u], Some((_, Part::Exclusion | Part::Marker))),
            |u| matches!(self.owner[u], Some((_, Part::Accept | Part::Marker))),
        ) {
            return Err(Error::Invalid {
                rule: None,
                message: "invalid NFA role layout".into(),
            });
        }
        let mut marks = Marks {
            seen: vec![0; self.edges.len()],
            epoch: 0,
        };
        // Root 0 loops on every byte, so unanchored searches restart at every boundary.
        let init = self.prune(self.closure(&mut marks, &[0], true, false)?);
        let mut intern = BTreeMap::from([((true, init.clone()), 0)]);
        let mut states = vec![init];
        let mut rows = vec![];
        let tests = self
            .edges
            .iter()
            .flatten()
            .filter_map(|(e, _)| {
                if let Edge::Bytes(m) = e {
                    Some(*m)
                } else {
                    None
                }
            })
            .collect::<BTreeSet<_>>();
        let mut classes = BTreeMap::new();
        let repr: Vec<usize> = (0..ALPHABET)
            .map(|b| {
                *classes
                    .entry(
                        tests
                            .iter()
                            .map(|m| accepts_byte(*m, bit(b as u8)))
                            .collect::<Vec<_>>(),
                    )
                    .or_insert(b)
            })
            .collect();
        if !super::closure::check_classes(&self.edges, &repr) {
            return Err(Error::Invalid {
                rule: None,
                message: "invalid NFA byte classes".into(),
            });
        }
        let mut work = 0usize;
        while rows.len() < states.len() {
            let i = rows.len();
            let active = states[i].clone();
            work += active
                .iter()
                .map(|&j| self.edges[j].len() + 1)
                .sum::<usize>()
                * classes.len();
            if work > SUBSET_WORK {
                return Err(Error::Automaton {
                    budget: "subset construction",
                    limit: SUBSET_WORK,
                });
            }
            let at_end = self.closure(&mut marks, &active, i == 0, true)?;
            let winner = winner(&self.tags, &|v| {
                super::priority::contains_sorted(&at_end, v)
            });
            let next = transitions(&repr, |b| {
                let dst = targets(&self.edges, &active, bit(b as u8));
                let dest = self.prune(self.closure(&mut marks, &dst, false, false)?);
                let key = (false, dest);
                Ok(if let Some(&id) = intern.get(&key) {
                    id
                } else {
                    let id = states.len();
                    if id >= MAX_STATES {
                        return Err(Error::Automaton {
                            budget: "DFA states",
                            limit: MAX_STATES,
                        });
                    }
                    states.push(key.1.clone());
                    intern.insert(key, id);
                    id
                })
            })?;
            rows.push(State { winner, next })
        }
        Ok(rows)
    }
}

/// A minimized, non-empty recognition DFA whose minimization passed
/// `simulation::check`. Constructed only through `RecognitionDfa::compile`.
pub(super) struct RecognitionDfa {
    states: Vec<State>,
}

impl RecognitionDfa {
    pub fn compile(rules: &[Rule<'_>], prune: bool) -> Result<Self> {
        if rules.len() > super::MAX_ROUTES {
            return Err(Error::TooManyRoutes {
                routes: rules.len(),
                limit: super::MAX_ROUTES,
            });
        }
        // Compute prefix lengths once. Original IDs break ties in declaration order.
        let mut ranked: Vec<_> = rules
            .iter()
            .enumerate()
            .map(|(id, rule)| super::priority::key(rule.kind, rule.path.as_bytes(), id))
            .collect();
        ranked.sort_unstable_by_key(|&(kind, depth, id)| (kind, std::cmp::Reverse(depth), id));
        let mut seen = vec![false; ranked.len()];
        if !super::priority::check_rank_order(&ranked, &mut seen) {
            return Err(Error::Invalid {
                rule: None,
                message: "invalid route priority ordering".into(),
            });
        }
        let mut nfa = Nfa::new(prune);
        for (_, _, id) in ranked {
            nfa.add(id as u32, &rules[id])?;
        }
        let raw = nfa.determinize()?;
        let states = minimize(&raw)?;
        if states.is_empty() {
            return Err(Error::Invalid {
                rule: None,
                message: "minimized recognition DFA is empty".into(),
            });
        }
        Ok(Self { states })
    }

    pub fn states(&self) -> &[State] {
        &self.states
    }
}

impl std::ops::Deref for RecognitionDfa {
    type Target = [State];

    fn deref(&self) -> &[State] {
        &self.states
    }
}

// Refine by output and successor class. First occurrence order keeps the
// initial state at zero and makes the generated program deterministic.
pub(super) fn minimize(rows: &[State]) -> Result<Vec<State>> {
    let mut group = vec![0; rows.len()];
    let mut work = MINIMIZE_WORK;
    loop {
        work = work.checked_sub(rows.len()).ok_or(Error::Automaton {
            budget: "DFA minimization",
            limit: MINIMIZE_WORK,
        })?;
        let mut classes = HashMap::new();
        let mut reduced = vec![];
        let ids = rows
            .iter()
            .map(|r| {
                let row = State {
                    winner: r.winner,
                    next: r.next.map(|s| group[s]),
                };
                *classes.entry(row.clone()).or_insert_with(|| {
                    reduced.push(row);
                    reduced.len() - 1
                })
            })
            .collect::<Vec<_>>();
        if ids == group {
            verify(rows, &reduced, &ids)?;
            return Ok(reduced);
        }
        group = ids;
    }
}

impl crate::simulation::MachineRow for State {
    const WIDTH: usize = ALPHABET;

    fn same_finish(&self, other: &Self) -> bool {
        self.winner == other.winner
    }

    fn edge(&self, column: usize) -> (usize, usize) {
        (self.next[column], 0)
    }
}

pub(super) fn verify(source: &[State], target: &[State], map: &[usize]) -> Result<()> {
    if !crate::simulation::check(source, target, map) {
        return Err(Error::Invalid {
            rule: None,
            message: "invalid DFA state map".into(),
        });
    }
    Ok(())
}

#[test]
fn closure_respects_anchors_cycles_and_epoch_wrap() {
    let mut nfa = Nfa::new(false);
    nfa.edges = vec![
        vec![(Edge::Always, 2), (Edge::Bytes(!0), 4)],
        vec![(Edge::End, 3)],
        vec![(Edge::Always, 0), (Edge::Start, 1)],
        vec![(Edge::Always, 1)],
        vec![],
    ];
    let mut marks = Marks {
        seen: vec![1; 5],
        epoch: u32::MAX,
    };
    for (start, end, expected) in [
        (true, true, vec![0, 1, 2, 3]),
        (true, false, vec![0, 1, 2]),
        (false, true, vec![0, 2]),
        (false, false, vec![0, 2]),
    ] {
        assert_eq!(
            nfa.closure(&mut marks, &[2, 0, 2], start, end).unwrap(),
            expected
        );
    }
    assert!(nfa.closure(&mut marks, &[], true, true).unwrap().is_empty());
}

#[test]
fn node_roles_agree_with_priority_rows() {
    let mut nfa = Nfa::new(true);
    for (id, kind, path) in [
        (2, Kind::Exact, "/a"),
        (0, Kind::Prefix, "/a"),
        (1, Kind::Regex, "a*"),
    ] {
        let rule = Rule {
            kind,
            path,
            exclude: &["/abc", "/ab", "/abc"],
            template: None,
        };
        nfa.add(id, &rule).unwrap();
    }
    for (rank, tag) in nfa.tags.iter().enumerate() {
        for (v, owner) in nfa.owner.iter().enumerate() {
            assert_eq!(
                matches!(owner, Some((r, Part::Accept)) if *r == rank),
                tag.accept == v
            );
            assert_eq!(
                matches!(owner, Some((r, Part::Marker)) if *r == rank),
                tag.exclusions.contains(&v)
            );
        }
    }
}
