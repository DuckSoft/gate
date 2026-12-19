//! A single morphism check for the route DFA and the tagged control graph.
//! Edge labels identify parallel register programs. Plain edges use zero.
pub trait MachineRow {
    const WIDTH: usize;
    fn same_finish(&self, other: &Self) -> bool;
    fn edge(&self, column: usize) -> (usize, usize);
}

/// Compare either two representations of the same graph or the
/// winner-only projection from tagged rows to plain rows.
pub trait Compare<T> {
    const WIDTH: usize;
    fn same_finish(&self, other: &T) -> bool;
    fn source(&self, column: usize) -> (usize, usize);
    fn target(other: &T, column: usize) -> (usize, usize);
}

impl<T: MachineRow> Compare<T> for T {
    const WIDTH: usize = T::WIDTH;
    fn same_finish(&self, other: &T) -> bool {
        MachineRow::same_finish(self, other)
    }
    fn source(&self, column: usize) -> (usize, usize) {
        self.edge(column)
    }
    fn target(other: &T, column: usize) -> (usize, usize) {
        other.edge(column)
    }
}

fn edges<S: Compare<T>, T>(a: &S, b: &T, map: &[usize]) -> bool {
    let mut k = 0;
    while k < S::WIDTH {
        let (p, op) = a.source(k);
        let (q, label) = S::target(b, k);
        if op != label || map[p] != q {
            return false;
        }
        k += 1;
    }
    true
}

pub fn check<S: Compare<T>, T>(source: &[S], target: &[T], map: &[usize]) -> bool {
    if source.is_empty() || map.len() != source.len() || map[0] != 0 {
        return false;
    }
    let mut i = 0;
    while i < source.len() {
        let a = &source[i];
        let b = &target[map[i]];
        if !a.same_finish(b) || !edges(a, b, map) {
            return false;
        }
        i += 1;
    }
    true
}
