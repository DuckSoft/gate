//! Skip distances count instructions after the current test. Forward-only
//! edges give a linear step bound without a runtime recursive evaluator.
use super::resolved::{ResolvedAtom, ResolvedExpr};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Atom {
    Subject(&'static str),
    Member(usize, &'static str),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Edge {
    Stop(bool),
    Skip(usize),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Test {
    pub atom: Atom,
    pub yes: Edge,
    pub no: Edge,
}

impl Edge {
    fn shift(self, n: usize) -> Self {
        match self {
            Self::Stop(_) => self,
            // Both distances lie in disjoint parts of the <=256-node tree.
            Self::Skip(d) => Self::Skip(n + d),
        }
    }
}

impl ResolvedExpr {
    fn leaves(&self) -> usize {
        match self {
            Self::Atom(_) => 1,
            Self::Both(left, right) | Self::Either(left, right) => left.leaves() + right.leaves(),
        }
    }

    fn emit(&self, tests: &mut Vec<Test>, yes: Edge, no: Edge) {
        match self {
            Self::Atom(ResolvedAtom::Subject(v)) => tests.push(Test {
                atom: Atom::Subject(v),
                yes,
                no,
            }),
            Self::Atom(ResolvedAtom::Member(slot, v)) => tests.push(Test {
                atom: Atom::Member(slot.0, v),
                yes,
                no,
            }),
            Self::Both(left, right) => {
                let right_len = right.leaves();
                left.emit(tests, Edge::Skip(0), no.shift(right_len));
                right.emit(tests, yes, no);
            }
            Self::Either(left, right) => {
                let right_len = right.leaves();
                left.emit(tests, yes.shift(right_len), Edge::Skip(0));
                right.emit(tests, yes, no);
            }
        }
    }
}

pub(super) fn lower(tree: &ResolvedExpr) -> Vec<Test> {
    let mut code = Vec::with_capacity(tree.leaves());
    tree.emit(&mut code, Edge::Stop(true), Edge::Stop(false));
    code
}

pub fn validate(code: &[Test], fields: usize) -> Result<(), &'static str> {
    if code.is_empty() || code.len() > 256 {
        return Err("invalid tape length");
    }
    for (pc, test) in code.iter().enumerate() {
        if matches!(test.atom, Atom::Member(slot, _) if slot >= fields) {
            return Err("unknown claim slot");
        }
        for edge in [test.yes, test.no] {
            if matches!(edge, Edge::Skip(n) if n >= code.len() - pc - 1) {
                return Err("jump outside policy");
            }
        }
    }
    Ok(())
}

// Comparison builds only. Consume exactly one test per step even when both
// branches are equal. A bad jump returns None, never a grant.
pub fn run(code: &[Test], mut read: impl FnMut(Atom) -> bool) -> Option<bool> {
    let mut pc = 0usize;
    loop {
        let test = code.get(pc)?;
        let edge = if read(test.atom) { test.yes } else { test.no };
        match edge {
            Edge::Stop(value) => return Some(value),
            Edge::Skip(n) => pc = pc.checked_add(1)?.checked_add(n)?,
        }
    }
}
