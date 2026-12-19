//! Thompson repetition for a recognition graph. The sink owns the
//! allocation and edge budgets and compiles nested expressions.
pub trait Builder {
    type Body;
    type Error;

    fn fresh(&mut self) -> Result<usize, Self::Error>;
    fn epsilon(&mut self, a: usize, b: usize) -> Result<(), Self::Error>;
    fn body(&mut self, expr: &Self::Body, a: usize, b: usize) -> Result<(), Self::Error>;
}

pub fn repeat<B: Builder>(
    sink: &mut B,
    expr: &B::Body,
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
