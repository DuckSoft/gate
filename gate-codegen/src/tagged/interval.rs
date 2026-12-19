//! Intersect the intervals on which all consuming instructions and
//! the route DFA agree. The first byte is always included.
use std::ops::Range;

/// The caller supplies the first transition ending at or after start.
pub fn restrict(bytes: &mut Range<u8>, lo: u8, hi: u8) -> bool {
    if bytes.start < lo {
        bytes.end = bytes.end.min(lo);
        false
    } else {
        bytes.end = bytes.end.min(hi.saturating_add(1));
        true
    }
}

pub fn route_end(bytes: &Range<u8>, next: &[usize]) -> usize {
    let start = bytes.start as usize;
    let mut end = start + 1;
    while end < bytes.end as usize && next[end] == next[start] {
        end += 1;
    }
    end
}
