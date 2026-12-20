//! Unified core regular-expression IR and 7-instruction ordered capture bytecode.
//!
//! Pure, zero-external-dependency Rust extracted directly via Aeneas and verified
//! against `Contract.Pattern` and `Spec.Regex.Program`. Both `automaton.rs`
//! (recognition NFA) and `tagged/search.rs` (capture tracker) lower from this
//! single IR, eliminating the external `regex_automata::NFA` from production search.

// Explicit `match` on `Option` avoids `core::ops::Try` trait desugaring in Aeneas.
#![allow(clippy::question_mark)]

/// Binary core regex IR over ASCII canonical paths (bytes `0..128`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreExpr {
    Empty,
    Fail,
    /// Bit `b` (for `0 <= b < 128`) is set iff ASCII byte `b` matches.
    Class(u128),
    Start,
    End,
    Capture(usize, Box<CoreExpr>),
    Concat(Box<CoreExpr>, Box<CoreExpr>),
    Alt(Box<CoreExpr>, Box<CoreExpr>),
    /// Bounded or unbounded repetition: `(sub, min, max, greedy)`.
    Repeat(Box<CoreExpr>, u32, Option<u32>, bool),
}

/// Ordered capture bytecode matching `Spec.Regex.Inst` 1-to-1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Inst {
    Fail,
    Accept,
    Fork(usize, usize),
    BeginPath(usize),
    EndPath(usize),
    Save(usize, usize),
    Byte(u8, u8, usize),
}

/// Anchored capture program with all instruction targets in `0..code.len()`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Program {
    pub entry: usize,
    pub code: Vec<Inst>,
}

/// Sound check: if this returns `true`, every accepting walk of `e` must pass
/// a `Start` assertion before consuming any byte or accepting, so unanchored
/// restarts away from position 0 cannot match.
pub fn is_always_start_anchored(e: &CoreExpr) -> bool {
    match e {
        CoreExpr::Start => true,
        CoreExpr::Capture(_, sub) => is_always_start_anchored(sub),
        CoreExpr::Concat(a, _) => is_always_start_anchored(a),
        CoreExpr::Alt(a, b) => is_always_start_anchored(a) && is_always_start_anchored(b),
        CoreExpr::Repeat(sub, min, _, _) => *min > 0 && is_always_start_anchored(sub),
        CoreExpr::Empty | CoreExpr::Fail | CoreExpr::Class(_) | CoreExpr::End => false,
    }
}

fn push_inst(code: &mut Vec<Inst>, inst: Inst, limit: usize) -> Option<usize> {
    let id = code.len();
    if id >= limit {
        return None;
    }
    code.push(inst);
    Some(id)
}

fn bit_set(mask: u128, b: u8) -> bool {
    ((mask >> b) & 1) != 0
}

fn find_run_end(mask: u128, mut hi: u8) -> u8 {
    while hi < 127 && bit_set(mask, hi + 1) {
        hi += 1;
    }
    hi
}

/// Compile an ASCII byte bitmask (`0..128`) into a right-nested chain of
/// disjoint `Byte(lo, hi, next)` leaves joined by `Fork` (or `Fail` if empty).
fn compile_class(code: &mut Vec<Inst>, mask: u128, next: usize, limit: usize) -> Option<usize> {
    let mut entry: Option<usize> = None;
    let mut b: u8 = 0;
    while b < 128 {
        if bit_set(mask, b) {
            let hi = find_run_end(mask, b);
            let leaf = match push_inst(code, Inst::Byte(b, hi, next), limit) {
                Some(id) => id,
                None => return None,
            };
            entry = match entry {
                None => Some(leaf),
                Some(prev) => match push_inst(code, Inst::Fork(prev, leaf), limit) {
                    Some(id) => Some(id),
                    None => return None,
                },
            };
            if hi == 127 {
                b = 128;
            } else {
                b = hi + 1;
            }
        } else {
            b += 1;
        }
    }
    match entry {
        Some(id) => Some(id),
        None => push_inst(code, Inst::Fail, limit),
    }
}

fn make_fork(greedy: bool, body: usize, skip: usize) -> Inst {
    if greedy {
        Inst::Fork(body, skip)
    } else {
        Inst::Fork(skip, body)
    }
}

fn compile_optional(
    code: &mut Vec<Inst>,
    sub: &CoreExpr,
    mut cont: usize,
    mut count: u32,
    greedy: bool,
    limit: usize,
) -> Option<usize> {
    while count > 0 {
        let body = match compile_expr(code, sub, cont, limit) {
            Some(id) => id,
            None => return None,
        };
        cont = match push_inst(code, make_fork(greedy, body, cont), limit) {
            Some(id) => id,
            None => return None,
        };
        count -= 1;
    }
    Some(cont)
}

fn compile_mandatory(
    code: &mut Vec<Inst>,
    sub: &CoreExpr,
    mut cont: usize,
    mut count: u32,
    limit: usize,
) -> Option<usize> {
    while count > 0 {
        cont = match compile_expr(code, sub, cont, limit) {
            Some(id) => id,
            None => return None,
        };
        count -= 1;
    }
    Some(cont)
}

fn compile_expr(code: &mut Vec<Inst>, e: &CoreExpr, next: usize, limit: usize) -> Option<usize> {
    match e {
        CoreExpr::Empty => Some(next),
        CoreExpr::Fail => push_inst(code, Inst::Fail, limit),
        CoreExpr::Class(mask) => compile_class(code, *mask, next, limit),
        CoreExpr::Start => push_inst(code, Inst::BeginPath(next), limit),
        CoreExpr::End => push_inst(code, Inst::EndPath(next), limit),
        CoreExpr::Capture(group, sub) => {
            let open_slot = match group.checked_mul(2) {
                Some(base) => base,
                None => return None,
            };
            let close_slot = match open_slot.checked_add(1) {
                Some(s) => s,
                None => return None,
            };
            let end_pc = match push_inst(code, Inst::Save(close_slot, next), limit) {
                Some(id) => id,
                None => return None,
            };
            let body_pc = match compile_expr(code, sub, end_pc, limit) {
                Some(id) => id,
                None => return None,
            };
            push_inst(code, Inst::Save(open_slot, body_pc), limit)
        }
        CoreExpr::Concat(a, b) => {
            let b_pc = match compile_expr(code, b, next, limit) {
                Some(id) => id,
                None => return None,
            };
            compile_expr(code, a, b_pc, limit)
        }
        CoreExpr::Alt(a, b) => {
            let a_pc = match compile_expr(code, a, next, limit) {
                Some(id) => id,
                None => return None,
            };
            let b_pc = match compile_expr(code, b, next, limit) {
                Some(id) => id,
                None => return None,
            };
            push_inst(code, Inst::Fork(a_pc, b_pc), limit)
        }
        CoreExpr::Repeat(sub, min, max, greedy) => match max {
            Some(hi) => {
                if *hi < *min {
                    return push_inst(code, Inst::Fail, limit);
                }
                let opt_pc = match compile_optional(code, sub, next, *hi - *min, *greedy, limit) {
                    Some(id) => id,
                    None => return None,
                };
                compile_mandatory(code, sub, opt_pc, *min, limit)
            }
            None => {
                // Compile `sub*` as `(sub+)?` so nullable capture loops preserve
                // leftmost-first Perl/Rust regex semantics (rust-lang/regex#779).
                let plus_pc = match push_inst(code, Inst::Fail, limit) {
                    Some(id) => id,
                    None => return None,
                };
                let body_pc = match compile_expr(code, sub, plus_pc, limit) {
                    Some(id) => id,
                    None => return None,
                };
                code[plus_pc] = make_fork(*greedy, body_pc, next);
                if *min == 0 {
                    push_inst(code, make_fork(*greedy, body_pc, next), limit)
                } else {
                    compile_mandatory(code, sub, body_pc, *min - 1, limit)
                }
            }
        },
    }
}

/// Compile `e` wrapped in group 0 (`Save(0) .. e .. Save(1) -> Accept`).
pub fn compile_program(e: &CoreExpr, limit: usize) -> Option<Program> {
    let mut code = Vec::new();
    let accept_pc = match push_inst(&mut code, Inst::Accept, limit) {
        Some(id) => id,
        None => return None,
    };
    let close0 = match push_inst(&mut code, Inst::Save(1, accept_pc), limit) {
        Some(id) => id,
        None => return None,
    };
    let body = match compile_expr(&mut code, e, close0, limit) {
        Some(id) => id,
        None => return None,
    };
    let entry = match push_inst(&mut code, Inst::Save(0, body), limit) {
        Some(id) => id,
        None => return None,
    };
    Some(Program { entry, code })
}
