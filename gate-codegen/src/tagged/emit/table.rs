//! Table addresses below the cell count select a row. An address past
//! the table selects a finish. The last column is the EOF destination.
//! Every edge uses the same parallel assignment as a native branch.
use super::{answer, edge, parallel, Graph, Loc, Result, FIRST, WIDTH};
use crate::{
    emit::TABLE_CELL_LIMIT,
    tagged::{identity, limit},
    Error,
};
use std::{
    collections::{BTreeSet, HashMap},
    fmt::Write,
};

const TABLE_BYTES: usize = 32 << 20;

// The low bits hold the destination. The high bits select the parallel
// assignment. Use the narrowest power-of-two byte width for the host.
// A single byte literal avoids one Rust syntax node per table entry.
struct Cells {
    bytes: Vec<u8>,
    size: usize,
    shift: u32,
}

impl Cells {
    fn new(targets: usize, ops: usize, count: usize) -> Self {
        let shift = usize::BITS - (targets - 1).leading_zeros();
        let high = usize::BITS - ops.max(1).leading_zeros();
        let size = (shift + high).div_ceil(8).next_power_of_two() as usize;
        assert!(size <= 8);
        Self {
            bytes: Vec::with_capacity(count * size),
            size,
            shift,
        }
    }

    fn push(&mut self, low: usize, high: usize) {
        let value = (low as u64) | ((high as u64) << self.shift);
        self.bytes
            .extend_from_slice(&value.to_le_bytes()[..self.size]);
    }

    fn read(&self, cell: usize) -> (usize, usize) {
        let mut x = [0; 8];
        x[..self.size].copy_from_slice(&self.bytes[cell * self.size..(cell + 1) * self.size]);
        let value = u64::from_le_bytes(x);
        (
            (value & ((1 << self.shift) - 1)) as usize,
            (value >> self.shift) as usize,
        )
    }

    fn emit(&self, src: &mut String) {
        let size = self.size;
        let shift = self.shift;
        let mask = (1usize << shift) - 1;
        src.push_str("static DATA:&[u8]=b\"");
        src.extend(
            self.bytes
                .iter()
                .copied()
                .flat_map(std::ascii::escape_default)
                .map(char::from),
        );
        src.push_str("\";\n");
        writeln!(
            src,
            r#"#[inline]
fn cell(index:usize)->(usize,usize) {{
    let mut bytes = [0u8; 8];
    bytes[..{size}].copy_from_slice(&DATA.as_chunks::<{size}>().0[index]);
    let value = u64::from_le_bytes(bytes);
    ((value & {mask}) as usize,(value >> {shift}) as usize)
}}"#
        )
        .unwrap();
    }
}

// Group columns only if both fields agree on every row.
fn columns(graph: &Graph, rows: &[&Loc]) -> ([u8; 128], Vec<usize>) {
    let mut reps = vec![];
    let mut class = [0u8; 128];
    for b in 0..WIDTH {
        let c = reps
            .iter()
            .position(|&k| rows.iter().all(|l| edge(graph, l, k) == edge(graph, l, b)))
            .unwrap_or_else(|| {
                reps.push(b);
                reps.len() - 1
            });
        class[FIRST + b] = c as u8;
    }
    (class, reps)
}

pub(super) fn emit(
    graph: &Graph,
    locs: &[Loc],
    bank: usize,
    src: &mut String,
) -> Result<Vec<usize>> {
    let mut index = vec![usize::MAX; locs.len()];
    let rows: Vec<_> = locs.iter().filter(|l| l.table).collect();
    if rows.is_empty() {
        return Ok(index);
    }
    let (class, reps) = columns(graph, &rows);
    let width = reps.len();
    let stride = width + 1;
    let count = rows.len() * stride;
    if count > TABLE_CELL_LIMIT {
        return Err(Error::TableTooLarge {
            states: rows.len(),
            classes: width,
            limit: TABLE_CELL_LIMIT,
        });
    }

    let mut ids = HashMap::new();
    let mut finishes = vec![];
    for (row, (i, loc)) in locs.iter().enumerate().filter(|(_, l)| l.table).enumerate() {
        let finish = &graph.rows[loc.base].finish;
        let address = *ids.entry(finish).or_insert_with(|| {
            finishes.push(finish);
            count + finishes.len() - 1
        });
        index[i] = if graph.terminal(loc.base) {
            address
        } else {
            row * stride
        };
    }

    // Check the destination address even for a direct native handoff.
    // Immediate finishes require an identity loop on the original graph.
    for (i, loc) in locs.iter().enumerate().filter(|(_, l)| l.table) {
        let address = index[i];
        if address < count {
            assert_eq!(address % stride, 0);
            assert!(std::ptr::eq(rows[address / stride], loc));
        } else {
            assert!(graph.terminal(loc.base));
            assert_eq!(finishes[address - count], &graph.rows[loc.base].finish);
        }
    }
    let mut cells = Cells::new(count + finishes.len(), graph.ops.len(), count);
    let mut programs = BTreeSet::new();
    for (i, loc) in rows.iter().enumerate() {
        for &b in &reps {
            let e = edge(graph, loc, b);
            let op = if identity(&graph.ops[e.op]) {
                0
            } else {
                programs.insert(e.op);
                e.op + 1
            };
            assert_ne!(index[e.to], usize::MAX);
            cells.push(index[e.to], op);
        }
        let finish = &graph.rows[loc.base].finish;
        cells.push(ids[finish], 0);

        // Decode the final representation for every input, including EOF.
        // Even a transfer entering a terminal row must execute once.
        let (end, op) = cells.read(i * stride + width);
        assert_eq!(op, 0);
        assert_eq!(finishes[end - count], finish);
        for b in 0..WIDTH {
            let (to, op) = cells.read(i * stride + class[FIRST + b] as usize);
            let expected = edge(graph, loc, b);
            assert_eq!(to, index[expected.to]);
            if op == 0 {
                assert!(graph.ops[expected.op]
                    .iter()
                    .enumerate()
                    .all(|(j, &v)| v == super::Source::Old(j)));
            } else {
                assert_eq!(op - 1, expected.op);
            }
        }
    }
    let mut moves = String::new();
    let mut results = String::new();
    let payload = 128 + cells.bytes.len();
    for op in programs {
        writeln!(moves, "{}=>{{", op + 1).unwrap();
        parallel(&mut moves, &graph.ops[op]);
        moves.push_str("}\n");
        if payload + moves.len() > TABLE_BYTES {
            return Err(limit("tagged table bytes", TABLE_BYTES));
        }
    }
    for (i, f) in finishes.iter().enumerate() {
        writeln!(results, "{i}=>{},", answer(f)).unwrap();
        if payload + moves.len() + results.len() > TABLE_BYTES {
            return Err(limit("tagged table bytes", TABLE_BYTES));
        }
    }
    cells.emit(src);
    writeln!(
        src,
        r#"static CLASS: [u8; 128] = {class:?};
fn table(path: &[u8], mut i: usize, mut state: usize, r: &mut [usize; {bank}]) -> Option<(RouteId, Spans)> {{
    while state < {count} {{
        let Some(&b) = path.get(i) else {{
            state = cell(state + {width}).0;
            break;
        }};
        let (next, op) = cell(state + CLASS[b as usize] as usize);
        i += 1;
        match op {{
            0 => {{}},
            {moves}
            _ => unreachable!(),
        }}
        state = next;
    }}
    match state - {count} {{
        {results}
        _ => unreachable!(),
    }}
}}"#
    ).unwrap();
    Ok(index)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn packed_destinations_and_transfers_round_trip() {
        for (targets, ops, size) in [
            (1, 1, 1),
            (64, 3, 1),
            (65, 3, 2),
            (256, 255, 2),
            (257, 255, 4),
            (65536, 65535, 4),
            (65537, 65535, 8),
        ] {
            let mut cells = Cells::new(targets, ops, 3);
            assert_eq!(cells.size, size);
            for (i, pair) in [(0, ops), (targets - 1, 0), (targets - 1, ops)]
                .into_iter()
                .enumerate()
            {
                cells.push(pair.0, pair.1);
                assert_eq!(cells.read(i), pair);
            }
        }
    }
}
