use super::{Error, Kind, Result, Rule};
use regex::Regex;
use regex_automata::util::interpolate;
use std::collections::HashMap;

#[derive(Debug, PartialEq)]
pub enum Piece {
    Text(String),
    Group(usize),
}

#[derive(Debug, Default, PartialEq)]
pub struct Template {
    pub pieces: Vec<Piece>,
    /// Group indices in order of first use. Named aliases share slots.
    pub groups: Vec<usize>,
}

fn flush(plan: &mut Template, literal: &mut String) {
    if !literal.is_empty() {
        plan.pieces.push(Piece::Text(std::mem::take(literal)));
    }
}

fn parse(re: &Regex, replacement: &str) -> Template {
    let names: HashMap<_, _> = re
        .capture_names()
        .enumerate()
        .filter_map(|(i, name)| Some((name?, i)))
        .collect();
    let mut slots = HashMap::new();
    let mut plan = Template::default();
    let mut text = String::new();
    // Let the same parser used by Captures::expand handle greediness,
    // malformed references, missing names, and dollar escaping.
    interpolate::string(
        replacement,
        |index, literal| {
            if index >= re.captures_len() {
                return;
            }
            flush(&mut plan, literal);
            let slot = *slots.entry(index).or_insert_with(|| {
                plan.groups.push(index);
                plan.groups.len() - 1
            });
            plan.pieces.push(Piece::Group(slot));
        },
        |name| names.get(name).copied(),
        &mut text,
    );
    flush(&mut plan, &mut text);
    plan
}

pub(super) fn compile(
    rules: &[Rule<'_>],
    templates: &[Option<&str>],
) -> Result<Vec<Option<Template>>> {
    if templates.len() != rules.len() {
        return Err(Error::Invalid {
            rule: None,
            message: "route and template counts differ".into(),
        });
    }
    let mut bytes = 0;
    rules
        .iter()
        .zip(templates)
        .enumerate()
        .map(|(id, (r, t))| {
            if r.kind != Kind::Regex {
                return Ok(None);
            }
            let invalid = |message| Error::Invalid {
                rule: Some(id),
                message,
            };
            // Retain the old startup acceptance check even for unreachable patterns.
            let re = Regex::new(r.path).map_err(|e| invalid(e.to_string()))?;
            let Some(t) = t.filter(|s| s.contains('$')) else {
                return Ok(None);
            };
            bytes += t.len();
            if bytes > 4 * 1024 * 1024 {
                return Err(invalid("regex replacements exceed 4 MiB per host".into()));
            }
            let plan = parse(&re, t);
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
            "${0}$$$1",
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
    }
}
