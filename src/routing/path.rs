//! The selector alphabet is printable ASCII. Construct this type only while
//! canonicalizing so selection never needs a second validation scan.
//!
//! `canon_bytes` and its byte helpers are pure, allocation-minimal, and
//! extracted directly through Aeneas (`Shared/PathProof.lean`) to prove exact
//! equivalence with `Spec.Path.canon`.
pub(crate) struct CanonicalPath(String);

impl CanonicalPath {
    pub(crate) fn into_string(self) -> String {
        self.0
    }
    #[cfg(test)]
    pub(super) fn checked(path: &str) -> Self {
        assert!(path.bytes().all(|b| b.is_ascii_graphic()));
        Self(path.to_owned())
    }
}

impl std::ops::Deref for CanonicalPath {
    type Target = str;
    fn deref(&self) -> &str {
        &self.0
    }
}

impl std::fmt::Display for CanonicalPath {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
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

#[allow(clippy::manual_range_contains)]
fn is_plain(b: u8) -> bool {
    b >= 33 && b <= 126 && b != b'#' && b != b'%' && b != b'?' && b != b'\\'
}

fn is_encoded(b: u8) -> bool {
    b >= 32 && b != b'%' && b != b'/' && b != b'\\' && b != 127 && !is_unreserved(b)
}

fn has_no_double_slash(p: &[u8]) -> bool {
    let mut i = 1;
    while i < p.len() {
        if p[i - 1] == b'/' && p[i] == b'/' {
            return false;
        }
        i += 1;
    }
    true
}

fn has_no_dot_segments(p: &[u8]) -> bool {
    // 0 = segment start, 1 = ".", 2 = "..", 3 = other (safe).
    let mut state: u8 = 0;
    let mut i = 1;
    while i < p.len() {
        let b = p[i];
        if b == b'/' {
            if state == 1 || state == 2 {
                return false;
            }
            state = 0;
        } else if b == b'.' {
            if state == 0 {
                state = 1;
            } else if state == 1 {
                state = 2;
            } else {
                state = 3;
            }
        } else {
            state = 3;
        }
        i += 1;
    }
    state != 1 && state != 2
}

fn valid_shape(p: &[u8]) -> bool {
    if p.is_empty() || p[0] != b'/' {
        return false;
    }
    has_no_double_slash(p) && has_no_dot_segments(p)
}

#[allow(clippy::question_mark)]
fn scan_and_print(input: &[u8]) -> Option<Vec<u8>> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < input.len() {
        let c = input[i];
        if c == b'%' {
            if input.len() - i < 3 {
                return None;
            }
            let hi = match hex_digit(input[i + 1]) {
                Some(d) => d,
                None => return None,
            };
            let lo = match hex_digit(input[i + 2]) {
                Some(d) => d,
                None => return None,
            };
            let v = hi * 16 + lo;
            if is_unreserved(v) {
                out.push(v);
            } else if is_encoded(v) {
                out.push(b'%');
                out.push(hex_upper(v / 16));
                out.push(hex_upper(v % 16));
            } else {
                return None;
            }
            i += 3;
        } else if c < 128 {
            if !is_plain(c) {
                return None;
            }
            out.push(c);
            i += 1;
        } else {
            // Clients should percent-encode non-ASCII bytes. Encode raw ones
            // here so that routing and upstreams only ever see ASCII paths.
            out.push(b'%');
            out.push(hex_upper(c / 16));
            out.push(hex_upper(c % 16));
            i += 1;
        }
    }
    Some(out)
}

#[allow(clippy::question_mark)]
pub(crate) fn canon_bytes(input: &[u8]) -> Option<Vec<u8>> {
    let out = match scan_and_print(input) {
        Some(v) => v,
        None => return None,
    };
    if valid_shape(&out) {
        Some(out)
    } else {
        None
    }
}

pub(crate) fn canon(path: &str) -> Option<CanonicalPath> {
    let out = canon_bytes(path.as_bytes())?;
    let s = String::from_utf8(out).ok()?;
    debug_assert!(s.is_ascii());
    Some(CanonicalPath(s))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonicalizes_percent_encoding_utf8_and_rejects_bad_shapes() {
        assert_eq!(canon("/").unwrap().as_ref() as &str, "/");
        assert_eq!(canon("/a/b").unwrap().as_ref() as &str, "/a/b");
        assert_eq!(
            canon("/%61/%7E/café").unwrap().as_ref() as &str,
            "/a/~/caf%C3%A9"
        );
        assert_eq!(canon("/%20/%3a").unwrap().as_ref() as &str, "/%20/%3A");
        assert_eq!(
            canon("/.../.a/..b/a.").unwrap().as_ref() as &str,
            "/.../.a/..b/a."
        );
        for bad in [
            "", "a/b", "//", "/a//b", "/.", "/..", "/./a", "/a/.", "/a/../b", "/%2e", "/%2E%2e",
            "/%2f", "/%5c", "/%25", "/%1f", "/%7f", "/%2", "/%ZZ", "/a b", "/a?b", "/a#b", "/a\\b",
        ] {
            assert!(canon(bad).is_none(), "expected rejection for {bad:?}");
        }
    }
}
