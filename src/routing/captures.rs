//! The only tag values that survive selection are the winning spans. They
//! use absolute byte offsets plus one, reserving zero for nonparticipation.
use super::{bounds, RouteId, Text};
use anyhow::{ensure, Result};

type Span = (usize, usize);

pub(super) enum Spans {
    Empty,
    One(Span),
    Two([Span; 2]),
    Many(Box<[Span]>),
}

impl Spans {
    #[allow(dead_code)] // Instantiated by generated hosts.
    pub(super) fn new(values: &[Span]) -> Self {
        match values {
            [] => Self::Empty,
            [a] => Self::One(*a),
            [a, b] => Self::Two([*a, *b]),
            many => Self::Many(many.into()),
        }
    }

    fn values(&self) -> &[Span] {
        match self {
            Self::Empty => &[],
            Self::One(v) => std::slice::from_ref(v),
            Self::Two(v) => v,
            Self::Many(v) => v,
        }
    }
}

// A configured site can have no capture templates at all.
#[allow(dead_code)]
pub(super) enum Piece {
    Text(Text),
    Group(usize),
}

#[derive(Clone, Copy)]
pub(super) struct Selector {
    pub run: fn(&[u8]) -> Option<(RouteId, Spans)>,
    pub plans: &'static [Option<&'static [Piece]>],
}

pub(crate) struct Captures<'p> {
    path: &'p str,
    plan: Option<&'static [Piece]>,
    spans: Spans,
}

impl<'p> Captures<'p> {
    pub(crate) fn path(&self) -> &'p str {
        self.path
    }

    pub(super) fn new(path: &'p str, plan: Option<&'static [Piece]>, spans: Spans) -> Result<Self> {
        let values = spans.values();
        ensure!(
            bounds::check_spans(path.len(), values),
            "invalid capture span in compiled selector"
        );
        for &(a, b) in values {
            if a > 0 {
                ensure!(
                    path.is_char_boundary(a - 1) && path.is_char_boundary(b - 1),
                    "invalid capture span in compiled selector"
                );
            }
        }
        if let Some(pieces) = plan {
            let count = values.len();
            for piece in pieces {
                if let Piece::Group(slot) = *piece {
                    ensure!(
                        bounds::check_group_slot(slot, count),
                        "capture group out of range in compiled selector"
                    );
                }
            }
        }
        Ok(Self { path, plan, spans })
    }

    #[cfg(test)]
    pub(crate) fn literal(path: &'p str) -> Self {
        Self {
            path,
            plan: None,
            spans: Spans::new(&[]),
        }
    }

    pub(super) fn get(&self, slot: usize) -> Option<&'p str> {
        let (a, b) = self.spans.values()[slot];
        (a != 0).then(|| &self.path[a - 1..b - 1])
    }

    // Interpolate dollars once, then replace {path} in the concatenated
    // result. A token may straddle literal and captured fragments.
    pub(crate) fn expand(&self, template: &str) -> String {
        let Some(plan) = self.plan else {
            return template.replace("{path}", self.path);
        };
        let mut text = String::with_capacity(template.len());
        for piece in plan {
            match piece {
                Piece::Text(s) => text.push_str(s),
                Piece::Group(i) => text.push_str(self.get(*i).unwrap_or("")),
            }
        }
        if text.contains("{path}") {
            text.replace("{path}", self.path)
        } else {
            text
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_ranges_preserve_missing_empty_and_joined_tokens() {
        let plan = &[
            Piece::Text("/dst{"),
            Piece::Group(0),
            Piece::Text("th}"),
            Piece::Group(1),
            Piece::Group(2),
        ];
        let caps = Captures::new("/pa", Some(plan), Spans::new(&[(2, 4), (0, 0), (4, 4)])).unwrap();
        assert_eq!(caps.get(0), Some("pa"));
        assert_eq!(caps.get(1), None);
        assert_eq!(caps.get(2), Some(""));
        assert_eq!(caps.expand(""), "/dst/pa");
        for bad in [(2, 1), (0, 1), (1, 0), (1, 5)] {
            assert!(Captures::new("/pa", None, Spans::new(&[bad])).is_err());
        }
        // Out-of-range group slot in plan fails closed instead of panicking in `get`.
        assert!(Captures::new("/pa", Some(plan), Spans::new(&[(2, 4), (0, 0)])).is_err());
        assert_eq!(Captures::literal("/ab").expand("/$$1{path}"), "/$$1/ab");
    }
}
