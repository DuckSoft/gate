//! Plain DFA rows and their table representation.
pub(crate) const ALPHABET: usize = 128;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct State {
    pub(crate) winner: Option<u32>,
    pub(crate) next: [usize; ALPHABET],
}

fn encode(row: &State) -> usize {
    match row.winner {
        Some(id) => id as usize + 1,
        None => 0,
    }
}

pub(crate) fn terminal(row: &State, id: usize) -> bool {
    let mut b = 0;
    while b < ALPHABET {
        if row.next[b] != id {
            return false;
        }
        b += 1;
    }
    true
}

/// Compute terminal status once per table row, even when many edges
/// share a target. Native handoffs still need the ordinary row offsets.
pub(crate) fn targets(
    states: &[State],
    ids: &[usize],
    width: usize,
    tag: usize,
    offsets: &mut [usize],
    addresses: &mut [Option<usize>],
) {
    let mut i = 0;
    while i < ids.len() {
        let id = ids[i];
        let row = &states[id];
        let offset = i * (width + 1);
        offsets[id] = offset;
        addresses[id] = Some(if terminal(row, id) {
            tag + encode(row)
        } else {
            offset
        });
        i += 1;
    }
}

/// Missing addresses are transitions out of the table partition.
pub(crate) fn cells(
    states: &[State],
    ids: &[usize],
    columns: &[usize],
    addresses: &[Option<usize>],
    out: &mut Vec<usize>,
) {
    let mut i = 0;
    while i < ids.len() {
        let row = &states[ids[i]];
        let mut j = 0;
        while j < columns.len() {
            let target = row.next[columns[j]];
            out.push(addresses[target].unwrap());
            j += 1;
        }
        out.push(encode(row));
        i += 1;
    }
}

fn signature(states: &[State], ids: &[usize], b: usize) -> Vec<usize> {
    let mut column = Vec::with_capacity(ids.len());
    let mut i = 0;
    while i < ids.len() {
        column.push(states[ids[i]].next[b]);
        i += 1;
    }
    column
}

/// Intern destination columns in byte order. The first byte in each
/// class supplies the column stored in every table row.
pub(crate) fn columns(
    states: &[State],
    ids: &[usize],
    class: &mut [u8],
    reps: &mut Vec<usize>,
    mut intern: impl FnMut(Vec<usize>, usize) -> usize,
) {
    let mut b = 0;
    while b < ALPHABET {
        let key = signature(states, ids, b);
        let next = reps.len();
        let index = intern(key, next);
        if index == next {
            reps.push(b);
        }
        class[b] = index as u8;
        b += 1;
    }
}
