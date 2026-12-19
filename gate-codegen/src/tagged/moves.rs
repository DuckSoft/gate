//! Lower parallel register transfers to the changed cells, in destination order.
//! Both native branches and packed-table programs use this traversal.

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Source {
    Unset,
    Old(usize),
    // On a consuming edge the boundary is before the byte. At EOF it
    // denotes the full input length, including after an early return.
    Boundary,
}

pub fn lower(op: &[Source], assign: &mut impl FnMut(usize, Source)) {
    let mut j = 0;
    while j < op.len() {
        let v = op[j];
        if !matches!(v, Source::Old(i) if i == j) {
            assign(j, v);
        }
        j += 1;
    }
}
