//! Bit fields shared by table construction and its readback check.
pub(crate) fn pack(low: usize, high: usize, shift: u32) -> u64 {
    (low as u64) | ((high as u64) << shift)
}

pub(crate) fn unpack(value: u64, shift: u32) -> (usize, usize) {
    (
        (value & ((1 << shift) - 1)) as usize,
        (value >> shift) as usize,
    )
}

/// Read a completed row back through its byte classes. The last column
/// is reserved for EOF, which must finish without a transfer.
#[allow(dead_code)] // Retained for existing Readback.lean proof; table.rs calls panic-free check_row.
pub(crate) fn verify(
    base: usize,
    width: usize,
    classes: &[u8],
    finish: usize,
    read: impl Fn(usize) -> (usize, usize),
    expected: impl Fn(usize) -> (usize, usize),
) {
    let (end, op) = read(base + width);
    assert!(end == finish && op == 0);
    let mut b = 0;
    while b < classes.len() {
        let col = classes[b] as usize;
        assert!(col < width);
        let (to, op) = read(base + col);
        let (target, command) = expected(b);
        assert!(to == target && op == command);
        b += 1;
    }
}

fn check_row_loop(
    base: usize,
    width: usize,
    classes: &[u8],
    read: &impl Fn(usize) -> (usize, usize),
    expected: &impl Fn(usize) -> (usize, usize),
) -> bool {
    let mut b = 0;
    while b < classes.len() {
        let col = classes[b] as usize;
        if col >= width || base > usize::MAX - col {
            return false;
        }
        let (to, op) = read(base + col);
        let (target, command) = expected(b);
        if to != target || op != command {
            return false;
        }
        b += 1;
    }
    true
}

/// Panic-free readback check for one packed table row across all byte classes
/// and its trailing EOF cell.
pub(crate) fn check_row(
    base: usize,
    width: usize,
    classes: &[u8],
    finish: usize,
    read: impl Fn(usize) -> (usize, usize),
    expected: impl Fn(usize) -> (usize, usize),
) -> bool {
    if base > usize::MAX - width {
        return false;
    }
    let (end, op) = read(base + width);
    if end != finish || op != 0 {
        return false;
    }
    check_row_loop(base, width, classes, &read, &expected)
}

fn check_row_locs(
    loc_count: usize,
    row_count: usize,
    row_loc: &[usize],
    is_table: &impl Fn(usize) -> bool,
) -> bool {
    let mut r = 0;
    while r < row_count {
        let loc = row_loc[r];
        if loc >= loc_count || !is_table(loc) {
            return false;
        }
        r += 1;
    }
    true
}

#[allow(clippy::too_many_arguments, clippy::manual_is_multiple_of)]
fn check_table_locs(
    loc_count: usize,
    row_count: usize,
    stride: usize,
    count: usize,
    finish_count: usize,
    index: &[usize],
    row_loc: &[usize],
    is_table: &impl Fn(usize) -> bool,
    is_terminal: &impl Fn(usize) -> bool,
    finish_matches: &impl Fn(usize, usize) -> bool,
) -> bool {
    let mut i = 0;
    while i < loc_count {
        if is_table(i) {
            let addr = index[i];
            if addr < count {
                if is_terminal(i) || addr % stride != 0 {
                    return false;
                }
                let row = addr / stride;
                if row >= row_count || row_loc[row] != i {
                    return false;
                }
            } else {
                let exit = addr - count;
                if !is_terminal(i) || exit >= finish_count || !finish_matches(i, exit) {
                    return false;
                }
            }
        }
        i += 1;
    }
    true
}

/// Validate packed table address assignment: every non-terminal table location
/// maps to its aligned row offset, and every terminal table location maps to a
/// matching finish address past the cell table.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_addresses(
    loc_count: usize,
    row_count: usize,
    stride: usize,
    finish_count: usize,
    index: &[usize],
    row_loc: &[usize],
    is_table: impl Fn(usize) -> bool,
    is_terminal: impl Fn(usize) -> bool,
    finish_matches: impl Fn(usize, usize) -> bool,
) -> bool {
    if stride == 0 || index.len() != loc_count || row_loc.len() != row_count {
        return false;
    }
    if row_count > usize::MAX / stride {
        return false;
    }
    let count = row_count * stride;
    if finish_count > usize::MAX - count {
        return false;
    }
    if !check_row_locs(loc_count, row_count, row_loc, &is_table) {
        return false;
    }
    check_table_locs(
        loc_count,
        row_count,
        stride,
        count,
        finish_count,
        index,
        row_loc,
        &is_table,
        &is_terminal,
        &finish_matches,
    )
}
