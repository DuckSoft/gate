//! Tagged control rows and the register layout checked before and after reduction.
//! Program storage and route plans remain with the calling compiler.
use super::Source;

pub const FIRST: usize = b'!' as usize;
pub const WIDTH: usize = b'~' as usize - FIRST + 1;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Edge {
    pub to: usize,
    pub op: usize,
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub struct Finish {
    pub winner: Option<u32>,
    pub values: Vec<Source>,
}

#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub struct Row {
    pub count: usize,
    pub finish: Finish,
    pub edges: [Edge; WIDTH],
}

fn validate(values: &[Source], count: usize, expected: usize) {
    assert!(values.len() == expected);
    let mut i = 0;
    while i < values.len() {
        let value = values[i];
        if let Source::Old(slot) = value {
            assert!(slot < count);
        }
        i += 1;
    }
}

/// Check simultaneous transfers against the source and destination widths.
/// Successful validation also guarantees paired, in-range capture endpoints.
pub fn check<'a>(rows: &[Row], op: impl Fn(usize) -> &'a [Source], groups: impl Fn(u32) -> usize) {
    assert!(rows[0].count == 0);
    let mut i = 0;
    while i < rows.len() {
        let row = &rows[i];
        let n = match row.finish.winner {
            Some(id) => groups(id),
            None => 0,
        };
        validate(&row.finish.values, row.count, 2 * n);
        let mut k = 0;
        while k < WIDTH {
            let e = row.edges[k];
            validate(op(e.op), row.count, rows[e.to].count);
            k += 1;
        }
        i += 1;
    }
}
