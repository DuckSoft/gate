//! Pure, slice-only `$`-interpolation parser matching `regex::Captures::expand`.
//! Extracted directly via Aeneas and verified against `Contract.Template`.

#[derive(Debug, PartialEq, Eq)]
pub enum RawPiece {
    Text(Vec<u8>),
    Group(usize),
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct RawTemplate {
    pub pieces: Vec<RawPiece>,
    /// Capture group indices in order of first use. Named aliases share slots.
    pub groups: Vec<usize>,
}

#[derive(Clone, Copy)]
enum ParsedNumber {
    Group(usize),
    OutOfRange,
    NotNumber,
}

#[allow(clippy::manual_range_contains)]
fn is_digit(b: u8) -> bool {
    b >= b'0' && b <= b'9'
}

#[allow(clippy::manual_range_contains)]
fn is_cap_letter(b: u8) -> bool {
    is_digit(b) || (b >= b'a' && b <= b'z') || (b >= b'A' && b <= b'Z') || b == b'_'
}

fn scan_cap_end(bytes: &[u8], mut k: usize) -> usize {
    while k < bytes.len() && is_cap_letter(bytes[k]) {
        k += 1;
    }
    k
}

fn scan_close_brace(bytes: &[u8], mut k: usize) -> Option<usize> {
    while k < bytes.len() {
        if bytes[k] == b'}' {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// Starting at `bytes[pos] == b'$'`, find a capture reference `(cap_start, cap_end, next_pos)`.
#[allow(clippy::manual_map)]
fn find_ref(bytes: &[u8], pos: usize) -> Option<(usize, usize, usize)> {
    if pos + 1 >= bytes.len() {
        return None;
    }
    if bytes[pos + 1] == b'{' {
        match scan_close_brace(bytes, pos + 2) {
            Some(close) => Some((pos + 2, close, close + 1)),
            None => None,
        }
    } else {
        let end = scan_cap_end(bytes, pos + 1);
        if end == pos + 1 {
            None
        } else {
            Some((pos + 1, end, end))
        }
    }
}

/// Match Rust's `usize::from_str` (`^\+?[0-9]+$`), distinguishing overflow from
/// non-numeric capture names so Lean needs no word-size side-condition on names.
fn parse_decimal(bytes: &[u8], start: usize, end: usize) -> ParsedNumber {
    if start >= end {
        return ParsedNumber::NotNumber;
    }
    let first = if bytes[start] == b'+' {
        start + 1
    } else {
        start
    };
    if first >= end {
        return ParsedNumber::NotNumber;
    }
    let mut acc: usize = 0;
    let mut overflow = false;
    let mut j = first;
    while j < end {
        let b = bytes[j];
        if !is_digit(b) {
            return ParsedNumber::NotNumber;
        }
        let d = (b - b'0') as usize;
        match acc.checked_mul(10) {
            Some(scaled) => match scaled.checked_add(d) {
                Some(next) => acc = next,
                None => overflow = true,
            },
            None => overflow = true,
        }
        j += 1;
    }
    if overflow {
        ParsedNumber::OutOfRange
    } else {
        ParsedNumber::Group(acc)
    }
}

fn slice_eq(
    a: &[u8],
    a_start: usize,
    a_end: usize,
    b: &[u8],
    b_start: usize,
    b_end: usize,
) -> bool {
    let len = a_end - a_start;
    if len != b_end - b_start {
        return false;
    }
    let mut i = 0;
    while i < len {
        if a[a_start + i] != b[b_start + i] {
            return false;
        }
        i += 1;
    }
    true
}

fn matches_span(
    name_bytes: &[u8],
    span: Option<(usize, usize)>,
    bytes: &[u8],
    start: usize,
    end: usize,
) -> bool {
    match span {
        Some((ns, ne)) => slice_eq(bytes, start, end, name_bytes, ns, ne),
        None => false,
    }
}

fn find_name(
    name_bytes: &[u8],
    name_spans: &[Option<(usize, usize)>],
    bytes: &[u8],
    start: usize,
    end: usize,
) -> Option<usize> {
    let mut i = 0;
    while i < name_spans.len() {
        if matches_span(name_bytes, name_spans[i], bytes, start, end) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn resolve_ref(
    name_bytes: &[u8],
    name_spans: &[Option<(usize, usize)>],
    bytes: &[u8],
    start: usize,
    end: usize,
) -> Option<usize> {
    match parse_decimal(bytes, start, end) {
        ParsedNumber::Group(n) => {
            if n < name_spans.len() {
                Some(n)
            } else {
                None
            }
        }
        ParsedNumber::OutOfRange => None,
        ParsedNumber::NotNumber => find_name(name_bytes, name_spans, bytes, start, end),
    }
}

fn intern_group(groups: &mut Vec<usize>, group: usize) -> usize {
    let mut i = 0;
    while i < groups.len() {
        if groups[i] == group {
            return i;
        }
        i += 1;
    }
    let slot = groups.len();
    groups.push(group);
    slot
}

/// Parse `bytes` into merged literal pieces and deduplicated group slots.
/// `name_spans.len()` is the pattern's total capture group count (including group 0);
/// `name_spans[i] = Some((s, e))` records `&name_bytes[s..e]` as group `i`'s name.
pub fn parse(
    name_bytes: &[u8],
    name_spans: &[Option<(usize, usize)>],
    bytes: &[u8],
) -> RawTemplate {
    let mut pieces = Vec::new();
    let mut groups = Vec::new();
    let mut cur = Vec::new();
    let mut pos = 0;
    while pos < bytes.len() {
        let b = bytes[pos];
        if b != b'$' {
            cur.push(b);
            pos += 1;
        } else {
            let next = pos + 1;
            if next >= bytes.len() {
                cur.push(b'$');
                pos = next;
            } else if bytes[next] == b'$' {
                cur.push(b'$');
                pos = next + 1;
            } else {
                match find_ref(bytes, pos) {
                    None => {
                        cur.push(b'$');
                        pos = next;
                    }
                    Some((cap_start, cap_end, next_pos)) => {
                        if let Some(group) =
                            resolve_ref(name_bytes, name_spans, bytes, cap_start, cap_end)
                        {
                            if !cur.is_empty() {
                                pieces.push(RawPiece::Text(cur));
                                cur = Vec::new();
                            }
                            let slot = intern_group(&mut groups, group);
                            pieces.push(RawPiece::Group(slot));
                        }
                        pos = next_pos;
                    }
                }
            }
        }
    }
    if !cur.is_empty() {
        pieces.push(RawPiece::Text(cur));
    }
    RawTemplate { pieces, groups }
}
