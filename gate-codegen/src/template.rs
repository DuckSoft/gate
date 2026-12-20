use super::{hir, Error, Kind, Result, Rule};
use crate::interpolate::{self, RawPiece};
use crate::plans::{Piece, Template};

fn parse_with_names(capture_names: &[Option<String>], replacement: &str) -> Template {
    let mut name_bytes = Vec::new();
    let mut name_spans = Vec::with_capacity(capture_names.len());
    for name in capture_names {
        match name {
            Some(s) => {
                let start = name_bytes.len();
                name_bytes.extend_from_slice(s.as_bytes());
                name_spans.push(Some((start, name_bytes.len())));
            }
            None => name_spans.push(None),
        }
    }
    let raw = interpolate::parse(&name_bytes, &name_spans, replacement.as_bytes());
    let pieces = raw
        .pieces
        .into_iter()
        .map(|p| match p {
            RawPiece::Text(bytes) => {
                Piece::Text(String::from_utf8(bytes).expect("ASCII-delimited UTF-8 segment"))
            }
            RawPiece::Group(slot) => Piece::Group(slot),
        })
        .collect();
    Template {
        pieces,
        groups: raw.groups,
    }
}

pub(super) fn compile(rules: &[Rule<'_>]) -> Result<Vec<Option<Template>>> {
    let mut bytes = 0;
    rules
        .iter()
        .enumerate()
        .map(|(id, r)| {
            if r.kind != Kind::Regex {
                return Ok(None);
            }
            let invalid = |message| Error::Invalid {
                rule: Some(id),
                message,
            };
            // Parse through the unified HIR frontend even for unreachable patterns.
            let parsed = hir::parse(id, r.path)?;
            let Some(t) = r.template.filter(|s| s.contains('$')) else {
                return Ok(None);
            };
            bytes += t.len();
            if bytes > 4 * 1024 * 1024 {
                return Err(invalid("regex replacements exceed 4 MiB per host".into()));
            }
            let plan = parse_with_names(&parsed.capture_names, t);
            if plan.groups.len() > 256 {
                return Err(invalid(format!(
                    "{} referenced capture groups exceed the limit of 256",
                    plan.groups.len()
                )));
            }
            Ok(Some(plan))
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use regex::Regex;

    fn parse(re: &Regex, replacement: &str) -> Template {
        let names: Vec<Option<String>> = re.capture_names().map(|n| n.map(str::to_owned)).collect();
        parse_with_names(&names, replacement)
    }

    #[test]
    fn interpolation_matches_the_locked_engine() {
        let re = Regex::new(r"^(?P<id>a)?(b*)(.*)$").unwrap();
        for replacement in [
            "$1a",
            "$$1",
            "$id/$1/$0",
            "$missing$99",
            "$",
            "$$$$$0",
            "$18446744073709551615",
            "${1}a",
            "${id}${2}${3}",
            "${missing",
            "${x.y}",
            "é$$$2$3",
            "${+1}",
            "$+1",
            "${0}$$$1",
            "${}",
            "${foo$1}",
            "${missing$1",
            "$99999999999999999999999999",
            "${+99999999999999999999999999}",
            "${+}",
            "${-1}",
            "${01}",
            "$01",
            "${id}$id${1}$1",
            "prefix/$id/mid/$$/tail",
        ] {
            let plan = parse(&re, replacement);
            for input in ["", "a", "bb", "ab$1", "a{path}"] {
                let caps = re.captures(input).unwrap();
                let mut expected = String::new();
                caps.expand(replacement, &mut expected);
                let actual: String = plan
                    .pieces
                    .iter()
                    .map(|p| match p {
                        Piece::Text(s) => s.as_str(),
                        Piece::Group(i) => caps.get(plan.groups[*i]).map_or("", |m| m.as_str()),
                    })
                    .collect();
                assert_eq!(actual, expected, "{replacement:?}");
            }
        }
        assert_eq!(parse(&re, "$id/$1").groups, [1]);
        assert!(parse(&re, "$$1").groups.is_empty());
        // Verify O(1) stack usage on large templates.
        let large = format!("{}$1", "a".repeat(128 * 1024));
        let large_plan = parse(&re, &large);
        assert_eq!(large_plan.groups, [1]);
        assert_eq!(large_plan.pieces.len(), 2);
    }
}
