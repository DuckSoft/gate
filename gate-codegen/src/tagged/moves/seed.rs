//! Build the priority stack and the optional fallback at a byte boundary.
use super::{old, Source};

pub struct Seed<I> {
    pub stack: Vec<(I, Vec<Source>)>,
    pub fallback: Option<Vec<Source>>,
}

/// Try this position last. An existing fallback already beats a new start.
pub fn prepare<I: Copy>(
    base: usize,
    width: usize,
    pending: &[I],
    saved: bool,
    entry: Option<I>,
) -> Seed<I> {
    let mut stack = Vec::new();
    if !saved {
        if let Some(pc) = entry {
            stack.push((pc, vec![Source::Unset; width]));
        }
    }
    let mut i = pending.len();
    while i > 0 {
        i -= 1;
        stack.push((pending[i], old(base, i, width)));
    }
    let fallback = if saved {
        Some(old(base, pending.len(), width))
    } else {
        None
    };
    Seed { stack, fallback }
}
