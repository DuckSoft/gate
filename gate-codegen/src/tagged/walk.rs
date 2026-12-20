//! Ordered traversal of a Thompson closure. The caller resolves the instruction
//! for the current byte and charges budgets before returning its action.
pub enum Action<'a, I> {
    Skip,
    Accept,
    Jump(I),
    Write(I, usize),
    Split(I, I),
    /// General multi-way fanout retained for verified walk proofs (`Tagged/WalkFan.lean`).
    #[allow(dead_code)]
    Union(&'a [I]),
    Consume(I),
}

pub struct Output<I, T> {
    pub pending: Vec<I>,
    pub saved: bool,
    pub transfer: Vec<T>,
}

pub fn walk<'a, I: Copy + 'a, T: Copy, E>(
    mut stack: Vec<(I, Vec<T>)>,
    mut saved: Option<Vec<T>>,
    boundary: T,
    mut inspect: impl FnMut(I, usize, usize) -> Result<Action<'a, I>, E>,
    mut fresh: impl FnMut(I) -> bool,
) -> Result<Output<I, T>, E> {
    let mut pending = Vec::new();
    let mut transfer = Vec::new();
    while let Some((pc, mut tags)) = stack.pop() {
        match inspect(pc, stack.len(), pending.len())? {
            Action::Skip => (),
            Action::Accept => {
                // Keep earlier successors, replace the fallback and cut lower choices.
                saved = Some(tags);
                break;
            }
            Action::Jump(next) => stack.push((next, tags)),
            Action::Write(next, slot) => {
                tags[slot] = boundary;
                stack.push((next, tags));
            }
            Action::Split(a, b) => {
                stack.push((b, tags.clone()));
                stack.push((a, tags));
            }
            Action::Union(alts) => {
                let mut i = alts.len();
                while i > 0 {
                    i -= 1;
                    stack.push((alts[i], tags.clone()));
                }
            }
            Action::Consume(next) => {
                if fresh(next) {
                    pending.push(next);
                    transfer.extend_from_slice(&tags);
                }
            }
        }
    }
    let matched = saved.is_some();
    if let Some(values) = saved {
        transfer.extend_from_slice(&values);
    }
    Ok(Output {
        pending,
        saved: matched,
        transfer,
    })
}
