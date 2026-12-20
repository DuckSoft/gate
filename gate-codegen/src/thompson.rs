//! Thompson construction for a recognition graph. The sink owns the
//! allocation and edge budgets and compiles nested expressions.
pub trait Sink {
    type Error;

    fn fresh(&mut self) -> Result<usize, Self::Error>;
    fn epsilon(&mut self, a: usize, b: usize) -> Result<(), Self::Error>;
}

pub trait Builder<T>: Sink {
    fn body(&mut self, expr: &T, a: usize, b: usize) -> Result<(), Self::Error>;
}

pub fn repeat<T, B: Builder<T>>(
    sink: &mut B,
    expr: &T,
    mut a: usize,
    to: usize,
    min: u32,
    max: Option<u32>,
) -> Result<(), B::Error> {
    let mut i = 0;
    let copies = match max {
        Some(end) => end,
        None => min,
    };
    while i < copies {
        if i >= min {
            sink.epsilon(a, to)?;
        }
        let c = sink.fresh()?;
        sink.body(expr, a, c)?;
        a = c;
        i += 1;
    }
    if max.is_none() {
        // Private loop nodes keep repeated alternatives separate from siblings.
        let header = sink.fresh()?;
        sink.epsilon(a, header)?;
        let tail = sink.fresh()?;
        sink.body(expr, header, tail)?;
        sink.epsilon(tail, header)?;
        a = header;
    }
    sink.epsilon(a, to)
}

/// A literal and a concatenation share the same topology. In both
/// cases every item gets a private exit before the final epsilon.
/// Retained as a verified general combinator (`Frontend/SequenceProof.lean`).
#[allow(dead_code)]
pub fn sequence<T, B: Builder<T>>(
    sink: &mut B,
    items: &[T],
    mut a: usize,
    to: usize,
) -> Result<(), B::Error> {
    let mut i = 0;
    while i < items.len() {
        let next = sink.fresh()?;
        sink.body(&items[i], a, next)?;
        a = next;
        i += 1;
    }
    sink.epsilon(a, to)
}

/// Retained as a verified general combinator (`Frontend/SequenceProof.lean`).
#[allow(dead_code)]
pub fn alternatives<T, B: Builder<T>>(
    sink: &mut B,
    items: &[T],
    a: usize,
    to: usize,
) -> Result<(), B::Error> {
    let mut i = 0;
    while i < items.len() {
        sink.body(&items[i], a, to)?;
        i += 1;
    }
    Ok(())
}
