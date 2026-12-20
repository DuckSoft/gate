//! Table addresses below the cell count select a row. An address past
//! the table selects a finish. The last column is the EOF destination.
//! Every edge uses the same parallel assignment as a native branch.
mod cells;
use super::super::moves::{
    native::{write, TaggedFragment},
    packed,
};
use super::{edge, parallel, CheckedGraph, Graph, Loc, Result, FIRST, WIDTH};
use crate::{
    state::TABLE_CELL_LIMIT,
    tagged::{identity, limit},
    Error,
};
use std::collections::{BTreeSet, HashMap};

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
        let value = cells::pack(low, high, self.shift);
        self.bytes
            .extend_from_slice(&value.to_le_bytes()[..self.size]);
    }

    fn read(&self, cell: usize) -> (usize, usize) {
        let mut x = [0; 8];
        x[..self.size].copy_from_slice(&self.bytes[cell * self.size..(cell + 1) * self.size]);
        let value = u64::from_le_bytes(x);
        cells::unpack(value, self.shift)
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
        packed::cell(src, size, mask, shift);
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
    graph: &CheckedGraph,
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
    let mut row_locs = Vec::with_capacity(rows.len());
    for (row, (i, loc)) in locs.iter().enumerate().filter(|(_, l)| l.table).enumerate() {
        row_locs.push(i);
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

    // Validate the destination address map for every table location via the
    // extracted panic-free checker. Immediate finishes require an identity loop.
    if !cells::check_addresses(
        locs.len(),
        rows.len(),
        stride,
        finishes.len(),
        &index,
        &row_locs,
        |i| locs[i].table,
        |i| graph.terminal(locs[i].base),
        |i, f| finishes[f] == &graph.rows[locs[i].base].finish,
    ) {
        return Err(Error::Invalid {
            rule: None,
            message: "invalid packed table addresses".into(),
        });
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
            if index[e.to] >= count + finishes.len() {
                return Err(Error::Invalid {
                    rule: None,
                    message: "packed table transition target has no address".into(),
                });
            }
            cells.push(index[e.to], op);
        }
        let finish = &graph.rows[loc.base].finish;
        cells.push(ids[finish], 0);

        // Decode the final representation for every input, including EOF.
        // Even a transfer entering a terminal row must execute once.
        if !cells::check_row(
            i * stride,
            width,
            &class[FIRST..FIRST + WIDTH],
            ids[finish],
            |cell| cells.read(cell),
            |b| {
                let e = edge(graph, loc, b);
                let unchanged = identity(&graph.ops[e.op]);
                (index[e.to], if unchanged { 0 } else { e.op + 1 })
            },
        ) {
            return Err(Error::Invalid {
                rule: None,
                message: "packed table readback mismatch".into(),
            });
        }
    }
    let mut moves = String::new();
    let mut results = String::new();
    let payload = 128 + cells.bytes.len();
    for op in programs {
        write(&mut moves, TaggedFragment::Label(op + 1));
        parallel(&mut moves, &graph.ops[op]);
        write(&mut moves, TaggedFragment::Close);
        if payload + moves.len() > TABLE_BYTES {
            return Err(limit("tagged table bytes", TABLE_BYTES));
        }
    }
    for (i, f) in finishes.iter().enumerate() {
        packed::result(&mut results, i, f);
        if payload + moves.len() + results.len() > TABLE_BYTES {
            return Err(limit("tagged table bytes", TABLE_BYTES));
        }
    }
    cells.emit(src);
    src.push_str("static CLASS: [u8; 128] = ");
    crate::selectors::array(src, &class);
    packed::dispatch(src, bank, count, width, &moves, &results);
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
