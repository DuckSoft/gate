//! Ordered, leftmost-first closure delayed until the byte (or EOF) is known.
//! Each pattern owns its priority order and its fallback match, compiled from
//! the unified `regex_ir::Program` bytecode matching `Spec.Regex.Program`.
use super::walk::{walk, Action};
use super::{limit, Budget, Error, Result, Source, Template};
use crate::hir;
use crate::regex_ir::{compile_program, is_always_start_anchored, Inst, Program};
use std::{
    collections::{HashMap, HashSet},
    ops::Range,
};

const MAX_PROGRAM_INSTS: usize = (10 << 20) / size_of::<Inst>();

pub(super) struct Tracker {
    pub program: Program,
    pub anchored: bool,
    pub slots: HashMap<usize, usize>,
}

#[derive(Default, Clone, Debug, Hash, PartialEq, Eq)]
pub(super) struct Frontier {
    pub pending: Vec<usize>,
    pub saved: bool,
}

impl Tracker {
    pub fn new(id: usize, regex: &str, plan: &Template) -> Result<Self> {
        let parsed = hir::parse(id, regex)?;
        let anchored = is_always_start_anchored(&parsed.expr);
        let program = compile_program(&parsed.expr, MAX_PROGRAM_INSTS)
            .ok_or_else(|| limit("capture program instructions", MAX_PROGRAM_INSTS))?;
        let mut slots = HashMap::new();
        for (i, &g) in plan.groups.iter().enumerate() {
            if g >= parsed.capture_names.len() {
                return Err(Error::Invalid {
                    rule: Some(id),
                    message: format!("missing capture group {g} in capture program"),
                });
            }
            slots.insert(2 * g, 2 * i);
            slots.insert(2 * g + 1, 2 * i + 1);
        }
        Ok(Self {
            program,
            anchored,
            slots,
        })
    }

    pub fn memory_usage(&self) -> usize {
        self.program.code.len() * size_of::<Inst>()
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
        mut bytes: Option<&mut Range<u8>>,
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
        budget.spend(self.cells(f) + width)?;
        let entry = (start || !self.anchored).then_some(self.program.entry);
        let seed = super::moves::seed::prepare(base, width, &f.pending, f.saved, entry);
        let mut seen = HashSet::new();
        let mut successors = HashSet::new();
        let inspect = |pc: usize, depth: usize, pending: usize| -> Result<Action<'_, usize>> {
            budget.spend(1)?;
            check_size(depth + pending + 2)?;
            if !seen.insert(pc) {
                return Ok(Action::Skip);
            }
            Ok(match self.program.code[pc] {
                Inst::Fail => Action::Skip,
                Inst::Accept => Action::Accept,
                Inst::Fork(a, b) => {
                    budget.spend(width)?;
                    Action::Split(a, b)
                }
                Inst::BeginPath(next) => {
                    if start {
                        Action::Jump(next)
                    } else {
                        Action::Skip
                    }
                }
                Inst::EndPath(next) => {
                    if bytes.is_none() {
                        Action::Jump(next)
                    } else {
                        Action::Skip
                    }
                }
                Inst::Save(slot, next) => match self.slots.get(&slot) {
                    Some(&j) => Action::Write(next, j),
                    None => Action::Jump(next),
                },
                Inst::Byte(lo, hi, next) => {
                    if let Some(range) = bytes.as_deref_mut() {
                        if range.start <= hi && super::interval::restrict(range, lo, hi) {
                            Action::Consume(next)
                        } else {
                            Action::Skip
                        }
                    } else {
                        Action::Skip
                    }
                }
            })
        };
        let out = walk(seed.stack, seed.fallback, Source::Boundary, inspect, |pc| {
            successors.insert(pc)
        })?;
        Ok((
            Frontier {
                pending: out.pending,
                saved: out.saved,
            },
            out.transfer,
        ))
    }
}
