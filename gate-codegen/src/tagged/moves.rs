//! Lower parallel register transfers to the changed cells, in destination order.
//! Both native branches and packed-table programs use this traversal.

pub mod graph;
pub mod native;
pub mod packed;
pub mod render;
pub mod seed;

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

/// Panic-free lookup of one register operand through a projection layout.
/// A missing entry is dead (`None`). A live cell is represented by either a
/// constant absent endpoint or a register in the smaller bank.
pub fn rename(layout: &[Option<Source>], value: Source) -> Option<Source> {
    match value {
        Source::Old(i) => {
            if i < layout.len() {
                layout[i]
            } else {
                None
            }
        }
        other => Some(other),
    }
}

fn is_initial_slot(slot: Option<Source>) -> bool {
    !matches!(slot, Some(Source::Boundary))
}

/// The initial bank has every cell unset (`0`), so any layout without
/// `Boundary` entries relates the zero bank to itself.
pub fn initial_layout(layout: &[Option<Source>]) -> bool {
    let mut i = 0;
    while i < layout.len() {
        if !is_initial_slot(layout[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn check_finish_slot(layout: &[Option<Source>], old: Source, new: Source) -> bool {
    match rename(layout, old) {
        Some(renamed) => renamed == new,
        None => false,
    }
}

/// Check that every EOF capture operand in `old` renames to the matching
/// operand in `new` under `layout`.
pub fn finish_projection(layout: &[Option<Source>], old: &[Source], new: &[Source]) -> bool {
    if old.len() != new.len() {
        return false;
    }
    let mut i = 0;
    while i < old.len() {
        if !check_finish_slot(layout, old[i], new[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn check_cell(src: &[Option<Source>], slot: Option<Source>, value: Source, new: &[Source]) -> bool {
    let actual = match slot {
        None => return true,
        Some(Source::Unset) => Source::Unset,
        Some(Source::Old(k)) => {
            if k >= new.len() {
                return false;
            }
            new[k]
        }
        Some(Source::Boundary) => return false,
    };
    match rename(src, value) {
        Some(renamed) => renamed == actual,
        None => false,
    }
}

/// Pull every retained destination through both parallel transfers. The
/// check includes shared cells even when they are not representatives.
pub fn projection(
    src: &[Option<Source>],
    dst: &[Option<Source>],
    old: &[Source],
    new: &[Source],
) -> bool {
    if old.len() != dst.len() {
        return false;
    }
    let mut i = 0;
    while i < old.len() {
        if !check_cell(src, dst[i], old[i], new) {
            return false;
        }
        i += 1;
    }
    true
}

/// Endpoints of one pending thread or saved match in the old bank.
pub fn old(base: usize, thread: usize, width: usize) -> Vec<Source> {
    let offset = base + thread * width;
    let mut cells = Vec::with_capacity(width);
    let mut j = 0;
    while j < width {
        cells.push(Source::Old(offset + j));
        j += 1;
    }
    cells
}

/// Only an exact copy from each destination's own slot can be skipped.
/// Copying a prefix is also a no-op because only destination slots remain live.
pub fn identity(op: &[Source]) -> bool {
    let mut j = 0;
    while j < op.len() {
        let v = op[j];
        if !matches!(v, Source::Old(i) if i == j) {
            return false;
        }
        j += 1;
    }
    true
}
