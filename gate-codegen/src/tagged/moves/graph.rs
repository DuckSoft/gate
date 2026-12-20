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

fn validate(values: &[Source], count: usize, expected: usize) -> bool {
    if values.len() != expected {
        return false;
    }
    let mut i = 0;
    while i < values.len() {
        let value = values[i];
        if let Source::Old(slot) = value {
            if slot >= count {
                return false;
            }
        }
        i += 1;
    }
    true
}

fn check_edges<'a>(rows: &[Row], row: &Row, op: &impl Fn(usize) -> &'a [Source]) -> bool {
    let mut k = 0;
    while k < WIDTH {
        let e = row.edges[k];
        if e.to >= rows.len() || !validate(op(e.op), row.count, rows[e.to].count) {
            return false;
        }
        k += 1;
    }
    true
}

fn check_rows<'a>(
    rows: &[Row],
    op: &impl Fn(usize) -> &'a [Source],
    groups: &impl Fn(u32) -> usize,
) -> bool {
    let mut i = 0;
    while i < rows.len() {
        let row = &rows[i];
        let n = match row.finish.winner {
            Some(id) => groups(id),
            None => 0,
        };
        if n > usize::MAX / 2 || !validate(&row.finish.values, row.count, 2 * n) {
            return false;
        }
        if !check_edges(rows, row, op) {
            return false;
        }
        i += 1;
    }
    true
}

/// Check simultaneous transfers against the source and destination widths.
/// Successful validation also guarantees paired, in-range capture endpoints
/// and in-range transition targets without panicking.
pub fn check<'a>(
    rows: &[Row],
    op: impl Fn(usize) -> &'a [Source],
    groups: impl Fn(u32) -> usize,
) -> bool {
    if rows.is_empty() || rows[0].count != 0 {
        return false;
    }
    check_rows(rows, &op, &groups)
}

fn same_winner(a: Option<u32>, b: Option<u32>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

fn check_projected_edges<'a>(
    row_count: usize,
    src: &[Option<Source>],
    a: &Row,
    b: &Row,
    layout: &impl Fn(usize) -> &'a [Option<Source>],
    old_op: &impl Fn(usize) -> &'a [Source],
    new_op: &impl Fn(usize) -> &'a [Source],
) -> bool {
    let mut k = 0;
    while k < WIDTH {
        let ea = a.edges[k];
        let eb = b.edges[k];
        if ea.to >= row_count || ea.to != eb.to {
            return false;
        }
        if !super::projection(src, layout(ea.to), old_op(ea.op), new_op(eb.op)) {
            return false;
        }
        k += 1;
    }
    true
}

fn check_projected_rows<'a>(
    old_rows: &[Row],
    new_rows: &[Row],
    layout: &impl Fn(usize) -> &'a [Option<Source>],
    old_op: &impl Fn(usize) -> &'a [Source],
    new_op: &impl Fn(usize) -> &'a [Source],
) -> bool {
    let mut q = 0;
    while q < old_rows.len() {
        let a = &old_rows[q];
        let b = &new_rows[q];
        if !same_winner(a.finish.winner, b.finish.winner) {
            return false;
        }
        let src = layout(q);
        if !super::finish_projection(src, &a.finish.values, &b.finish.values) {
            return false;
        }
        if !check_projected_edges(old_rows.len(), src, a, b, layout, old_op, new_op) {
            return false;
        }
        q += 1;
    }
    true
}

/// Validate a whole-graph register projection (compaction or register sharing)
/// independently of the optimizer that produced `new_rows` and `layout`.
pub fn check_projection<'a>(
    old_rows: &[Row],
    new_rows: &[Row],
    layout: impl Fn(usize) -> &'a [Option<Source>],
    old_op: impl Fn(usize) -> &'a [Source],
    new_op: impl Fn(usize) -> &'a [Source],
) -> bool {
    if old_rows.is_empty() || old_rows.len() != new_rows.len() {
        return false;
    }
    if !super::initial_layout(layout(0)) {
        return false;
    }
    check_projected_rows(old_rows, new_rows, &layout, &old_op, &new_op)
}

fn is_terminal_edges<'a>(row: &Row, row_idx: usize, op: &impl Fn(usize) -> &'a [Source]) -> bool {
    let mut k = 0;
    while k < WIDTH {
        let e = row.edges[k];
        if e.to != row_idx || !super::identity(op(e.op)) {
            return false;
        }
        k += 1;
    }
    true
}

/// Check whether every graphic transition of `row` is an identity self-loop.
pub fn is_terminal<'a>(row: &Row, row_idx: usize, op: impl Fn(usize) -> &'a [Source]) -> bool {
    is_terminal_edges(row, row_idx, &op)
}

/// Panic-free maximum register count across all rows of a non-empty graph.
pub fn max_count(rows: &[Row]) -> Option<usize> {
    if rows.is_empty() {
        return None;
    }
    let mut max = rows[0].count;
    let mut i = 1;
    while i < rows.len() {
        if rows[i].count > max {
            max = rows[i].count;
        }
        i += 1;
    }
    Some(max)
}

#[allow(clippy::too_many_arguments)]
fn check_partition_edges(
    rows: &[Row],
    loc_count: usize,
    loc_idx: usize,
    loc_base: usize,
    loc_table: bool,
    base: &impl Fn(usize) -> usize,
    table: &impl Fn(usize) -> bool,
    next: &impl Fn(usize, usize) -> usize,
) -> bool {
    let row = &rows[loc_base];
    let mut k = 0;
    while k < WIDTH {
        let dst = next(loc_idx, k);
        if dst >= loc_count {
            return false;
        }
        if base(dst) != row.edges[k].to {
            return false;
        }
        if loc_table && !table(dst) {
            return false;
        }
        k += 1;
    }
    true
}

fn check_partition_locs(
    rows: &[Row],
    loc_count: usize,
    base: &impl Fn(usize) -> usize,
    table: &impl Fn(usize) -> bool,
    next: &impl Fn(usize, usize) -> usize,
) -> bool {
    let mut i = 0;
    while i < loc_count {
        let b = base(i);
        if b >= rows.len() {
            return false;
        }
        if !check_partition_edges(rows, loc_count, i, b, table(i), base, table, next) {
            return false;
        }
        i += 1;
    }
    true
}

/// Validate that a prefix partition preserves the initial state, every graphic
/// transition's underlying graph row, and table-region closure.
pub fn check_partition(
    rows: &[Row],
    loc_count: usize,
    base: impl Fn(usize) -> usize,
    table: impl Fn(usize) -> bool,
    next: impl Fn(usize, usize) -> usize,
) -> bool {
    if rows.is_empty() || loc_count == 0 || base(0) != 0 {
        return false;
    }
    check_partition_locs(rows, loc_count, &base, &table, &next)
}
