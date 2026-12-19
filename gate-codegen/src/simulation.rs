//! A single morphism check for the route DFA and the tagged control graph.
//! Edge labels identify parallel register programs. Plain edges use zero.
pub trait MachineRow {
    const WIDTH: usize;
    fn same_finish(&self, other: &Self) -> bool;
    fn edge(&self, column: usize) -> (usize, usize);
}

fn edges<T: MachineRow>(a: &T, b: &T, map: &[usize]) -> bool {
    let mut k = 0;
    while k < T::WIDTH {
        let (p, op) = a.edge(k);
        let (q, label) = b.edge(k);
        if op != label || map[p] != q {
            return false;
        }
        k += 1;
    }
    true
}

pub fn check<T: MachineRow>(source: &[T], target: &[T], map: &[usize]) -> bool {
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
