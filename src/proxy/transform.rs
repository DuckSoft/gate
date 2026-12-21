//! Pure, zero-dependency request transformation kernels (Issue #42).
//!
//! All core byte algorithms live here using plain slices, indices, and `Vec<u8>`
//! so Charon + Aeneas extracts this module standalone with zero external
//! definitions (`verification/aeneas/Shared/TransformProof.lean`).

pub(crate) const MAX_CREDENTIAL_BYTES: usize = 4096;
#[allow(dead_code)]
pub(crate) const MAX_QUERY_NAME_BYTES: usize = 256;
pub(crate) const MAX_TARGET_BYTES: usize = 16384;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum HeaderClass {
    Application,
    AuthOnly,
    RemoveOnly,
    Reserved,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SelectionMode {
    All,
    Only,
    Except,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum TargetError {
    InvalidInput,
    TooLong,
}

#[allow(clippy::manual_range_contains)]
fn ascii_lower(b: u8) -> u8 {
    if b >= 65 && b <= 90 {
        b + 32
    } else {
        b
    }
}

#[allow(clippy::manual_range_contains)]
fn is_header_token_byte(b: u8) -> bool {
    (b >= 48 && b <= 57) || (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 45
}

fn is_header_token(name: &[u8]) -> bool {
    if name.is_empty() {
        return false;
    }
    let mut i = 0;
    while i < name.len() {
        if !is_header_token_byte(name[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn eq_lower(name: &[u8], lower: &[u8]) -> bool {
    if name.len() != lower.len() {
        return false;
    }
    let mut i = 0;
    while i < name.len() {
        if ascii_lower(name[i]) != lower[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn has_lower_prefix(name: &[u8], lower_prefix: &[u8]) -> bool {
    if name.len() < lower_prefix.len() {
        return false;
    }
    let mut i = 0;
    while i < lower_prefix.len() {
        if ascii_lower(name[i]) != lower_prefix[i] {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn classify_header(name: &[u8]) -> HeaderClass {
    if !is_header_token(name) {
        return HeaderClass::Reserved;
    }
    if eq_lower(name, b"cookie") {
        return HeaderClass::RemoveOnly;
    }
    if eq_lower(name, b"authorization") {
        return HeaderClass::AuthOnly;
    }
    if eq_lower(name, b"host")
        || eq_lower(name, b"content-length")
        || eq_lower(name, b"transfer-encoding")
        || eq_lower(name, b"connection")
        || eq_lower(name, b"keep-alive")
        || eq_lower(name, b"upgrade")
        || eq_lower(name, b"te")
        || eq_lower(name, b"trailer")
        || eq_lower(name, b"expect")
        || eq_lower(name, b"forwarded")
        || eq_lower(name, b"x-real-ip")
        || eq_lower(name, b"x-user")
        || eq_lower(name, b"x-email")
        || eq_lower(name, b"origin")
        || has_lower_prefix(name, b"proxy-")
        || has_lower_prefix(name, b"sec-websocket-")
        || has_lower_prefix(name, b"x-forwarded-")
        || has_lower_prefix(name, b"x-auth-request-")
        || has_lower_prefix(name, b"x-gate-")
    {
        return HeaderClass::Reserved;
    }
    HeaderClass::Application
}

fn is_ows(b: u8) -> bool {
    b == 9 || b == 32
}

#[allow(clippy::manual_range_contains)]
fn is_header_value_byte(b: u8) -> bool {
    b == 9 || (b >= 32 && b <= 126)
}

fn is_query_cred_byte(b: u8) -> bool {
    b >= 32 && b != 127
}

pub(crate) fn trimmed_credential_len(raw: &[u8]) -> usize {
    let n = raw.len();
    if n >= 2 && raw[n - 1] == 10 && raw[n - 2] == 13 {
        n - 2
    } else if n >= 1 && raw[n - 1] == 10 {
        n - 1
    } else {
        n
    }
}

pub(crate) fn valid_header_value(v: &[u8]) -> bool {
    if v.is_empty() {
        return false;
    }
    if is_ows(v[0]) || is_ows(v[v.len() - 1]) {
        return false;
    }
    let mut i = 0;
    while i < v.len() {
        if !is_header_value_byte(v[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[allow(clippy::collapsible_if)]
pub(crate) fn valid_header_prefix(p: &[u8]) -> bool {
    if !p.is_empty() {
        if is_ows(p[0]) {
            return false;
        }
    }
    let mut i = 0;
    while i < p.len() {
        if !is_header_value_byte(p[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn validate_credential_len(raw: &[u8], for_header: bool) -> Option<usize> {
    let len = trimmed_credential_len(raw);
    if len == 0 || len > MAX_CREDENTIAL_BYTES {
        return None;
    }
    if for_header {
        if is_ows(raw[0]) || is_ows(raw[len - 1]) {
            return None;
        }
        let mut i = 0;
        while i < len {
            if !is_header_value_byte(raw[i]) {
                return None;
            }
            i += 1;
        }
    } else {
        let mut i = 0;
        while i < len {
            if !is_query_cred_byte(raw[i]) {
                return None;
            }
            i += 1;
        }
    }
    Some(len)
}

#[allow(clippy::manual_range_contains)]
fn is_unreserved(b: u8) -> bool {
    if b >= b'0' && b <= b'9' {
        return true;
    }
    if b >= b'A' && b <= b'Z' {
        return true;
    }
    if b >= b'a' && b <= b'z' {
        return true;
    }
    b == b'-' || b == b'.' || b == b'_' || b == b'~'
}

fn hex_upper(nibble: u8) -> u8 {
    if nibble < 10 {
        nibble + b'0'
    } else {
        nibble + 55
    }
}

#[allow(clippy::manual_range_contains)]
fn hex_digit(c: u8) -> Option<u8> {
    if c >= b'0' && c <= b'9' {
        return Some(c - b'0');
    }
    if c >= b'A' && c <= b'F' {
        return Some(c - 55);
    }
    if c >= b'a' && c <= b'f' {
        return Some(c - 87);
    }
    None
}

pub(crate) fn percent_encode_component(val: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < val.len() {
        let b = val[i];
        if is_unreserved(b) {
            out.push(b);
        } else {
            out.push(b'%');
            out.push(hex_upper(b / 16));
            out.push(hex_upper(b % 16));
        }
        i += 1;
    }
    out
}

fn validate_raw_name_range(q: &[u8], start: usize, end: usize) -> bool {
    if start >= end || end > q.len() {
        return false;
    }
    let mut i = start;
    while i < end {
        if q[i] == b'%' {
            if end - i < 3 {
                return false;
            }
            if hex_digit(q[i + 1]).is_none() || hex_digit(q[i + 2]).is_none() {
                return false;
            }
            i += 3;
        } else {
            i += 1;
        }
    }
    true
}

#[allow(clippy::question_mark)]
fn decode_eq_name_range(
    q: &[u8],
    start: usize,
    end: usize,
    target: &[u8],
    t_start: usize,
    t_end: usize,
) -> bool {
    if start > end || end > q.len() || t_start > t_end || t_end > target.len() {
        return false;
    }
    let mut i = start;
    let mut j = t_start;
    while i < end {
        if j >= t_end {
            return false;
        }
        let byte = if q[i] == b'%' {
            if end - i < 3 {
                return false;
            }
            let hi = match hex_digit(q[i + 1]) {
                Some(d) => d,
                None => return false,
            };
            let lo = match hex_digit(q[i + 2]) {
                Some(d) => d,
                None => return false,
            };
            i += 3;
            hi * 16 + lo
        } else {
            let b = q[i];
            i += 1;
            b
        };
        if byte != target[j] {
            return false;
        }
        j += 1;
    }
    j == t_end
}

fn find_byte(s: &[u8], start: usize, end: usize, needle: u8) -> usize {
    let mut i = start;
    while i < end {
        if s[i] == needle {
            return i;
        }
        i += 1;
    }
    end
}

/// Membership test against a `&`-delimited packed table of valid query names
/// (e.g. `b"from&tag&to"`). Contiguous in memory with no nested borrows.
fn name_in_packed(q: &[u8], start: usize, end: usize, packed: &[u8]) -> bool {
    let n = packed.len();
    let mut pos = 0;
    while pos < n {
        let seg_end = find_byte(packed, pos, n, b'&');
        if seg_end > pos && decode_eq_name_range(q, start, end, packed, pos, seg_end) {
            return true;
        }
        pos = if seg_end < n { seg_end + 1 } else { n };
    }
    false
}

fn push_range(out: &mut Vec<u8>, s: &[u8], start: usize, end: usize) {
    let mut i = start;
    while i < end {
        out.push(s[i]);
        i += 1;
    }
}

pub(crate) fn retain_query(
    raw_query: &[u8],
    mode: SelectionMode,
    selected_packed: &[u8],
    assigned_packed: &[u8],
) -> Result<Vec<u8>, TargetError> {
    let mut out = Vec::new();
    let n = raw_query.len();
    let mut pos = 0;
    while pos < n {
        let seg_end = find_byte(raw_query, pos, n, b'&');
        if seg_end > pos {
            let name_end = find_byte(raw_query, pos, seg_end, b'=');
            if !validate_raw_name_range(raw_query, pos, name_end) {
                return Err(TargetError::InvalidInput);
            }
            let in_sel = match mode {
                SelectionMode::All => true,
                SelectionMode::Only => name_in_packed(raw_query, pos, name_end, selected_packed),
                SelectionMode::Except => !name_in_packed(raw_query, pos, name_end, selected_packed),
            };
            let keep = in_sel && !name_in_packed(raw_query, pos, name_end, assigned_packed);
            if keep {
                if !out.is_empty() {
                    out.push(b'&');
                }
                push_range(&mut out, raw_query, pos, seg_end);
            }
        }
        pos = if seg_end < n { seg_end + 1 } else { n };
    }
    Ok(out)
}

fn checked_add_bounded(a: usize, b: usize, max: usize) -> Option<usize> {
    if a > max {
        return None;
    }
    if b > max - a {
        return None;
    }
    Some(a + b)
}

#[allow(clippy::question_mark)]
pub(crate) fn checked_target_len(
    path_len: usize,
    retained_len: usize,
    suffix_len: usize,
    max_len: usize,
) -> Option<usize> {
    let q_sep = if retained_len == 0 && suffix_len == 0 {
        0
    } else {
        1
    };
    let amp_sep = if retained_len > 0 && suffix_len > 0 {
        1
    } else {
        0
    };
    let t0 = match checked_add_bounded(path_len, q_sep, max_len) {
        Some(v) => v,
        None => return None,
    };
    let t1 = match checked_add_bounded(t0, retained_len, max_len) {
        Some(v) => v,
        None => return None,
    };
    let t2 = match checked_add_bounded(t1, amp_sep, max_len) {
        Some(v) => v,
        None => return None,
    };
    checked_add_bounded(t2, suffix_len, max_len)
}

pub(crate) fn assemble_target(
    path: &[u8],
    retained: &[u8],
    suffix: &[u8],
    max_len: usize,
) -> Result<Vec<u8>, TargetError> {
    if checked_target_len(path.len(), retained.len(), suffix.len(), max_len).is_none() {
        return Err(TargetError::TooLong);
    }
    let mut out = Vec::new();
    push_range(&mut out, path, 0, path.len());
    let ret_empty = retained.is_empty();
    let suf_empty = suffix.is_empty();
    if ret_empty && suf_empty {
        return Ok(out);
    }
    out.push(b'?');
    push_range(&mut out, retained, 0, retained.len());
    if !ret_empty && !suf_empty {
        out.push(b'&');
    }
    push_range(&mut out, suffix, 0, suffix.len());
    Ok(out)
}
