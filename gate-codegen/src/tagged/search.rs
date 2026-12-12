//! Ordered, leftmost-first closure delayed until the byte (or EOF) is known.
//! Each pattern owns its priority order and its fallback match.
use super::{limit, Budget, Error, Result, Source, Template};
use regex_automata::{
    nfa::thompson::{State, NFA},
    util::{look::Look, primitives::StateID},
    PatternID,
};
use std::collections::{HashMap, HashSet};

pub(super) struct Tracker {
    pub nfa: NFA,
    pub slots: HashMap<usize, usize>,
}

#[derive(Default, Clone, Debug, Hash, PartialEq, Eq)]
pub(super) struct Frontier {
    pub pending: Vec<StateID>,
    pub saved: bool,
}

impl Tracker {
    pub fn new(id: usize, regex: &str, plan: &Template) -> Result<Self> {
        let nfa = NFA::compiler()
            .configure(NFA::config().nfa_size_limit(Some(10 << 20)))
            .build(regex)
            .map_err(|e| Error::Invalid {
                rule: Some(id),
                message: e.to_string(),
            })?;
        let mut slots = HashMap::new();
        for (i, &g) in plan.groups.iter().enumerate() {
            let (lo, hi) =
                nfa.group_info()
                    .slots(PatternID::ZERO, g)
                    .ok_or_else(|| Error::Invalid {
                        rule: Some(id),
                        message: format!("missing capture group {g} in Thompson graph"),
                    })?;
            slots.insert(lo, 2 * i);
            slots.insert(hi, 2 * i + 1);
        }
        Ok(Self { nfa, slots })
    }

    pub fn cells(&self, f: &Frontier) -> usize {
        self.slots.len() * (f.pending.len() + usize::from(f.saved))
    }

    /// Each thread has its own tuple of endpoints. The destination layout
    /// is pending threads in preference order followed by the saved match.
    pub fn advance(
        &self,
        f: &Frontier,
        base: usize,
        start: bool,
        byte: Option<u8>,
        budget: &mut Budget,
    ) -> Result<(Frontier, Vec<Source>)> {
        let width = self.slots.len();
        // Bound the transient frontier as well as retained programs. A
        // deep series of binary splits grows the stack like one large union.
        let max_threads = (32 << 20) / (32 + width * size_of::<Source>());
        let check_size = |threads: usize| {
            if threads > max_threads {
                Err(limit("tagged closure bytes", 32 << 20))
            } else {
                Ok(())
            }
        };
        check_size(f.pending.len() + 2)?;
        let old = |i: usize| {
            let offset = base + i * width;
            (offset..offset + width)
                .map(Source::Old)
                .collect::<Vec<_>>()
        };
        let mut stack = Vec::new();
        budget.spend(self.cells(f) + width)?;
        // The anchored entry tries this position exactly once, after all
        // earlier starts. No later start can improve an existing match.
        if !f.saved && (start || !self.nfa.is_always_start_anchored()) {
            stack.push((self.nfa.start_anchored(), vec![Source::Unset; width]));
        }
        for (i, &pc) in f.pending.iter().enumerate().rev() {
            stack.push((pc, old(i)));
        }
        let mut saved = f.saved.then(|| old(f.pending.len()));
        let mut out = Frontier::default();
        let mut transfer = Vec::new();
        let mut seen = HashSet::new();
        let mut successors = HashSet::new();
        while let Some((pc, mut tags)) = stack.pop() {
            budget.spend(1)?;
            check_size(stack.len() + out.pending.len() + 2)?;
            if !seen.insert(pc) {
                continue;
            }
            let mut consume = |next| {
                if successors.insert(next) {
                    out.pending.push(next);
                    transfer.extend_from_slice(&tags);
                }
            };
            match self.nfa.state(pc) {
                State::Fail => {}
                State::Match { .. } => {
                    // Higher-priority threads already advanced. Keep them,
                    // replacing only the fallback, and cut off lower choices.
                    saved = Some(tags);
                    break;
                }
                State::Look { look, next } => {
                    if match look {
                        Look::Start | Look::StartLF | Look::StartCRLF => start,
                        Look::End | Look::EndLF | Look::EndCRLF => byte.is_none(),
                        _ => unreachable!("the route compiler rejects word assertions"),
                    } {
                        stack.push((*next, tags));
                    }
                }
                State::Capture { slot, next, .. } => {
                    if let Some(&j) = self.slots.get(&slot.as_usize()) {
                        tags[j] = Source::Boundary;
                    }
                    stack.push((*next, tags));
                }
                State::Union { alternates } => {
                    budget.spend(alternates.len() * (1 + width))?;
                    check_size(stack.len() + out.pending.len() + alternates.len())?;
                    for &alt in alternates.iter().rev() {
                        stack.push((alt, tags.clone()));
                    }
                }
                State::BinaryUnion { alt1, alt2 } => {
                    budget.spend(width)?;
                    stack.push((*alt2, tags.clone()));
                    stack.push((*alt1, tags));
                }
                State::ByteRange { trans } => {
                    if byte.is_some_and(|b| trans.matches_byte(b)) {
                        consume(trans.next);
                    }
                }
                State::Sparse(ts) => {
                    if let Some(next) = byte.and_then(|b| ts.matches_byte(b)) {
                        consume(next);
                    }
                }
                State::Dense(ts) => {
                    if let Some(next) = byte.and_then(|b| ts.matches_byte(b)) {
                        consume(next);
                    }
                }
            }
        }
        if let Some(values) = saved {
            out.saved = true;
            transfer.extend(values);
        }
        Ok((out, transfer))
    }
}
