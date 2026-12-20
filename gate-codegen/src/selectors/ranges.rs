//! Group consecutive byte keys into inclusive Rust match patterns.
use super::Writer;

fn part(out: &mut impl Writer, first: bool, start: usize, end: usize) {
    if !first {
        out.text("|");
    }
    out.decimal(start);
    if start != end {
        out.text("..=");
        out.decimal(end);
    }
}

pub(crate) fn lower(out: &mut impl Writer, keys: &[usize]) {
    if keys.is_empty() {
        return;
    }
    let mut first = true;
    let mut start = keys[0];
    let mut end = start;
    let mut i = 1;
    while i < keys.len() {
        let b = keys[i];
        if b != end + 1 {
            part(out, first, start, end);
            first = false;
            start = b;
        }
        end = b;
        i += 1;
    }
    part(out, first, start, end);
}

fn check_arm_keys(keys: &[usize], first: usize, width: usize) -> bool {
    if keys.is_empty() {
        return false;
    }
    let mut i = 0;
    let mut prev = 0;
    while i < keys.len() {
        let b = keys[i];
        if b < first || b - first >= width {
            return false;
        }
        if i > 0 && b <= prev {
            return false;
        }
        prev = b;
        i += 1;
    }
    true
}

fn contains_key(keys: &[usize], target: usize) -> bool {
    let mut i = 0;
    while i < keys.len() {
        if keys[i] == target {
            return true;
        }
        i += 1;
    }
    false
}

fn find_arm<'a>(
    arm_count: usize,
    arm_keys: &impl Fn(usize) -> &'a [usize],
    byte: usize,
) -> Option<usize> {
    let mut a = 0;
    while a < arm_count {
        if contains_key(arm_keys(a), byte) {
            return Some(a);
        }
        a += 1;
    }
    None
}

fn check_all_arms<'a>(
    first: usize,
    width: usize,
    arm_count: usize,
    arm_keys: &impl Fn(usize) -> &'a [usize],
) -> bool {
    let mut a = 0;
    while a < arm_count {
        if !check_arm_keys(arm_keys(a), first, width) {
            return false;
        }
        a += 1;
    }
    true
}

fn check_all_bytes<'a>(
    first: usize,
    width: usize,
    arm_count: usize,
    arm_keys: &impl Fn(usize) -> &'a [usize],
    arm_matches: &impl Fn(usize, usize) -> bool,
    fallback_matches: &impl Fn(usize) -> bool,
) -> bool {
    let mut k = 0;
    while k < width {
        let byte = first + k;
        match find_arm(arm_count, arm_keys, byte) {
            Some(idx) => {
                if !arm_matches(idx, k) {
                    return false;
                }
            }
            None => {
                if !fallback_matches(k) {
                    return false;
                }
            }
        }
        k += 1;
    }
    true
}

/// Validate that native match arms + fallback decode every byte `first + k`
/// (`k < width`) to the expected destination/command, with each arm's keys
/// non-empty, strictly ascending, and in `[first, first + width)`.
pub(crate) fn check_groups<'a>(
    first: usize,
    width: usize,
    arm_count: usize,
    arm_keys: impl Fn(usize) -> &'a [usize],
    arm_matches: impl Fn(usize, usize) -> bool,
    fallback_matches: impl Fn(usize) -> bool,
) -> bool {
    if first > usize::MAX - width {
        return false;
    }
    if !check_all_arms(first, width, arm_count, &arm_keys) {
        return false;
    }
    check_all_bytes(
        first,
        width,
        arm_count,
        &arm_keys,
        &arm_matches,
        &fallback_matches,
    )
}
