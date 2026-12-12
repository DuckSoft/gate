//! The selector alphabet is printable ASCII. Construct this type only while
//! canonicalizing so selection never needs a second validation scan.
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

pub(crate) fn canon(path: &str) -> Option<CanonicalPath> {
    if !path.starts_with('/') || path.contains("//") {
        return None;
    }
    let mut out = Vec::with_capacity(path.len());
    let mut bytes = path.bytes();
    while let Some(c) = bytes.next() {
        if c == b'%' {
            let h = (bytes.next()? as char).to_digit(16)?;
            let l = (bytes.next()? as char).to_digit(16)?;
            let v = (h * 16 + l) as u8;
            if v < 32 || v == 127 || matches!(v, b'%' | b'/' | b'\\') {
                return None;
            }
            if v.is_ascii_alphanumeric() || b"-._~".contains(&v) {
                out.push(v)
            } else {
                out.extend(format!("%{v:02X}").bytes())
            }
        } else if c >= 128 {
            // Clients should percent-encode non-ASCII bytes. Encode raw ones
            // here so that routing and upstreams only ever see ASCII paths.
            out.extend(format!("%{c:02X}").bytes())
        } else {
            if matches!(c, b'\\' | b'?' | b'#') || c <= 32 || c == 127 {
                return None;
            }
            out.push(c)
        }
    }
    let s = String::from_utf8(out).ok()?;
    debug_assert!(s.is_ascii());
    (!s.split('/').any(|x| x == "." || x == "..")).then_some(CanonicalPath(s))
}
