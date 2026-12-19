//! Manifest lookup for immutable Nix inputs. No request-derived path is opened.
use super::*;
use http::{header, HeaderMap};
use serde::Deserialize;

#[derive(Deserialize)]
struct Variant<'a>(&'a str, u64, &'a str);
#[derive(Deserialize)]
struct Entry<'a>(String, &'a str, #[serde(borrow)] Vec<Variant<'a>>);
pub(super) struct Manifest(Vec<Entry<'static>>);

impl Manifest {
    pub(super) fn load(bundle: &Bundle) -> Result<Self> {
        let (version, rows): (u32, Vec<Entry<'static>>) = serde_json::from_slice(bundle.manifest)?;
        ensure!(
            version == 1 && rows.windows(2).all(|w| w[0].0 < w[1].0),
            "invalid asset manifest"
        );
        for Entry(key, _, variants) in &rows {
            ensure!(
                key.is_empty() || key.split('/').all(|s| !matches!(s, "" | "." | "..")),
                "invalid asset key"
            );
            ensure!(
                variants.first().is_some_and(|v| v.0 == "identity")
                    && variants
                        .iter()
                        .all(|v| matches!(v.0, "br" | "gzip" | "zstd" | "identity")
                            && v.2.len() == 64
                            && v.2.bytes().all(|b| b.is_ascii_hexdigit())),
                "invalid asset variants"
            );
        }
        Ok(Self(rows))
    }

    pub(super) fn check(&self, bundle: &Bundle) -> Result<()> {
        if let Some(f) = bundle.fallback {
            ensure!(
                self.find(f).is_some_and(|e| e.1 == "text/html"),
                "missing or non-HTML fallback {f}"
            );
        }
        Ok(())
    }

    fn find(&self, key: &str) -> Option<&Entry<'static>> {
        self.0
            .binary_search_by(|e| e.0.as_str().cmp(key))
            .ok()
            .map(|i| &self.0[i])
    }

    pub(super) async fn serve(
        &self,
        s: &mut Session,
        r: &Route,
        b: &Bundle,
        file: &FileAction,
        path: &str,
        key: &str,
    ) -> pingora::Result<bool> {
        use pingora::modules::http::compression::ResponseCompression;
        if let Some(module) = s.downstream_modules_ctx.get_mut::<ResponseCompression>() {
            module.adjust_level(0);
        }
        let mut entry = self.find(key);
        // A single-file derivation is mounted at exactly the declared path.
        if key.is_empty() && b.mount.is_some_and(|len| path.len() != len) {
            entry = None;
        }
        if entry.is_none() {
            if let Some(index) = b.index {
                let dir = key.trim_end_matches('/');
                let name = if dir.is_empty() {
                    index.to_owned()
                } else {
                    format!("{dir}/{index}")
                };
                entry = self.find(&name);
                // A slash redirect only makes sense on a subtree. An exact
                // mount must serve its index at the single declared URL.
                if entry.is_some() && r.matcher == RouteMatch::Prefix && !path.ends_with('/') {
                    if r.signed.is_some() {
                        return crate::proxy::reply(s, 404, &[], "").await;
                    }
                    let mut url = format!("{path}/");
                    if let Some(q) = s.req_header().uri.query() {
                        url.push('?');
                        url.push_str(q);
                    }
                    return crate::proxy::reply(s, 308, &[("location", &url)], "").await;
                }
            }
        }
        let req = s.req_header();
        let fallback = entry.is_none()
            && b.fallback.is_some()
            && !key
                .trim_end_matches('/')
                .rsplit('/')
                .next()
                .unwrap_or("")
                .contains('.');
        if fallback && preference(&req.headers, header::ACCEPT, "text/html").is_some_and(|q| q > 0)
        {
            entry = b.fallback.and_then(|k| self.find(k));
        }
        let vary = if fallback {
            "Accept-Encoding, Accept"
        } else {
            "Accept-Encoding"
        };
        let Some(Entry(key, mime, variants)) = entry else {
            return crate::proxy::reply(s, 404, &[("vary", vary)], "").await;
        };
        let ranged = req.method == "GET"
            && req.headers.get(header::RANGE).is_some_and(|v| {
                v.as_bytes().starts_with(b"bytes=") && !v.as_bytes().contains(&b',')
            });
        let Some(Variant(coding, len, hash)) = choose(variants, &req.headers, ranged) else {
            return crate::proxy::reply(s, 406, &[("vary", vary)], "").await;
        };
        let mut h = ResponseHeader::build(200, None)?;
        for &(k, v) in r.res_headers {
            h.insert_header(k, v)?;
        }
        if r.policy.is_some() || r.signed.is_some() || !r.networks.is_empty() {
            h.insert_header("cache-control", "private, no-store")?;
        } else if fallback || !h.headers.contains_key(header::CACHE_CONTROL) {
            h.insert_header("cache-control", "no-cache")?;
        }
        h.insert_header("vary", vary)?;
        h.insert_header("content-type", *mime)?;
        h.insert_header("etag", format!("\"{hash}\""))?;
        let body = if *coding == "identity" {
            Body::Stored(file.root, key)
        } else {
            h.insert_header("content-encoding", *coding)?;
            Body::Stored(b.directory, hash)
        };
        send_file(s, body, *len, h, file.download_name).await
    }
}

// Parse qvalues as thousandths. A malformed preference never grants a coding.
fn weight(raw: &str) -> Option<u16> {
    let (whole, frac) = raw.split_once('.').unwrap_or((raw, ""));
    if frac.len() > 3 || !frac.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let n = frac.bytes().fold(0u16, |v, b| v * 10 + (b - b'0') as u16)
        * 10u16.pow(3 - frac.len() as u32);
    match whole {
        "0" => Some(n),
        "1" if n == 0 => Some(1000),
        _ => None,
    }
}

fn preference(headers: &HeaderMap, field: header::HeaderName, token: &str) -> Option<u16> {
    headers
        .get_all(field)
        .iter()
        .filter_map(|s| s.to_str().ok())
        .flat_map(|s| s.split(','))
        .filter_map(|item| {
            let mut parts = item.split(';');
            if !parts.next()?.trim().eq_ignore_ascii_case(token) {
                return None;
            }
            for p in parts {
                let (k, v) = p.trim().split_once('=')?;
                if k.trim().eq_ignore_ascii_case("q") {
                    return Some(weight(v.trim()).unwrap_or(0));
                }
            }
            Some(1000)
        })
        .max()
}
fn choose<'a>(
    variants: &'a [Variant<'static>],
    headers: &HeaderMap,
    ranged: bool,
) -> Option<&'a Variant<'static>> {
    let quality = |coding| preference(headers, header::ACCEPT_ENCODING, coding);
    let wildcard = quality("*");
    let explicit = quality("identity");
    let identity = variants
        .first()
        .filter(|_| explicit.unwrap_or(if wildcard == Some(0) { 0 } else { 1000 }) > 0);
    if ranged && identity.is_some() {
        return identity;
    }
    let mut best = None;
    let mut score = 0;
    for v in variants.iter().skip(1) {
        let q = quality(v.0).or(wildcard).unwrap_or(0);
        if q > score {
            score = q;
            best = Some(v);
        }
    }
    if explicit.is_some_and(|q| q > score) {
        identity
    } else {
        best.or(identity)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn negotiate_supported_representations() {
        let variants = [
            Variant("identity", 100, ""),
            Variant("br", 10, ""),
            Variant("gzip", 20, ""),
        ];
        for (header, range, result) in [
            ("", false, Some("identity")),
            ("GZIP, br", false, Some("br")),
            ("gzip;q=0.9, br;q=0.05", false, Some("gzip")),
            ("identity;q=1, br;q=0.999", false, Some("identity")),
            ("br;q=0, *;q=1", false, Some("gzip")),
            ("*;q=0, identity;q=0.1", false, Some("identity")),
            ("*;q=0", false, None),
            ("zstd, identity;q=0", false, None),
            ("gzip;q=1.01, br;q=0.0001", false, Some("identity")),
            ("br", true, Some("identity")),
            ("br, identity;q=0", true, Some("br")),
        ] {
            let mut headers = HeaderMap::new();
            headers.insert(header::ACCEPT_ENCODING, header.parse().unwrap());
            assert_eq!(
                choose(&variants, &headers, range).map(|v| v.0),
                result,
                "{header}"
            );
        }
        let mut headers = HeaderMap::new();
        assert_eq!(choose(&variants, &headers, false).unwrap().0, "identity");
        headers.append(header::ACCEPT_ENCODING, "gzip;q=0.4".parse().unwrap());
        headers.append(header::ACCEPT_ENCODING, "br;q=0.8".parse().unwrap());
        assert_eq!(choose(&variants, &headers, false).unwrap().0, "br");
    }

    #[test]
    fn validate_the_selected_representation() {
        let tag = br#""abc""#;
        assert!(matches_validator(br#""a,b", "abc""#, tag, true));
        assert!(matches_validator(br#"W/"abc""#, tag, false));
        assert!(!matches_validator(br#"W/"abc""#, tag, true));
        assert!(!matches_validator(br#""def""#, tag, false));
        assert!(matches_validator(b"*", tag, true));
    }
}
