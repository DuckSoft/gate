//! Single frontend lowering from `regex_syntax::hir::Hir` into the unified
//! `CoreExpr` IR and capture-group name table shared by `automaton`,
//! `template`, and `tagged::search`.

use crate::closure::{bit, class_mask};
use crate::regex_ir::CoreExpr;
use crate::{encode, Error, Result};
use regex_syntax::hir::{Class, Hir, HirKind as H, Look};

pub(crate) struct ParsedPattern {
    pub expr: CoreExpr,
    /// Capture group names indexed by group ID (`names[0] == None`).
    pub capture_names: Vec<Option<String>>,
}

fn lower(rule: usize, h: &Hir, names: &mut Vec<Option<String>>) -> Result<CoreExpr> {
    Ok(match h.kind() {
        H::Empty => CoreExpr::Empty,
        H::Literal(l) => {
            let mut acc = CoreExpr::Empty;
            for &b in l.0.iter().rev() {
                let atom = CoreExpr::Class(bit(b));
                acc = match acc {
                    CoreExpr::Empty => atom,
                    rest => CoreExpr::Concat(Box::new(atom), Box::new(rest)),
                };
            }
            acc
        }
        H::Class(class) => {
            let mask = class_mask(|b| match class {
                Class::Unicode(c) => c
                    .ranges()
                    .iter()
                    .any(|r| r.start() <= b as char && b as char <= r.end()),
                Class::Bytes(c) => c.ranges().iter().any(|r| r.start() <= b && b <= r.end()),
            });
            CoreExpr::Class(mask)
        }
        // Routed paths never contain line breaks, so multiline anchors
        // are identical to plain start/end assertions.
        H::Look(Look::Start | Look::StartLF | Look::StartCRLF) => CoreExpr::Start,
        H::Look(Look::End | Look::EndLF | Look::EndCRLF) => CoreExpr::End,
        H::Look(_) => {
            return Err(Error::Unsupported {
                rule,
                feature: "word boundary (\\b or \\B)",
            });
        }
        H::Capture(c) => {
            let idx = c.index as usize;
            if idx >= names.len() {
                names.resize(idx + 1, None);
            }
            if let Some(name) = &c.name {
                names[idx] = Some(name.to_string());
            }
            let sub = lower(rule, &c.sub, names)?;
            CoreExpr::Capture(idx, Box::new(sub))
        }
        H::Concat(v) => {
            let mut items = Vec::with_capacity(v.len());
            for child in v {
                items.push(lower(rule, child, names)?);
            }
            let mut acc = CoreExpr::Empty;
            for item in items.into_iter().rev() {
                acc = match acc {
                    CoreExpr::Empty => item,
                    rest => CoreExpr::Concat(Box::new(item), Box::new(rest)),
                };
            }
            acc
        }
        H::Alternation(v) => {
            let mut items = Vec::with_capacity(v.len());
            for child in v {
                items.push(lower(rule, child, names)?);
            }
            let mut iter = items.into_iter().rev();
            let Some(mut acc) = iter.next() else {
                return Ok(CoreExpr::Fail);
            };
            for item in iter {
                acc = CoreExpr::Alt(Box::new(item), Box::new(acc));
            }
            acc
        }
        H::Repetition(r) => {
            let sub = lower(rule, &r.sub, names)?;
            CoreExpr::Repeat(Box::new(sub), r.min, r.max, r.greedy)
        }
    })
}

/// Parse an ASCII regex pattern into `CoreExpr` and its capture-name table.
pub(crate) fn parse(rule: usize, pattern: &str) -> Result<ParsedPattern> {
    if !pattern.is_ascii() {
        return Err(Error::Invalid {
            rule: Some(rule),
            message: format!(
                "pattern {:?} contains non-ASCII characters, but Gate matches \
                 percent-encoded paths; write {:?}",
                pattern,
                encode(pattern)
            ),
        });
    }
    let h = regex_syntax::parse(pattern).map_err(|e| Error::Invalid {
        rule: Some(rule),
        message: e.to_string(),
    })?;
    let mut capture_names = vec![None];
    let expr = lower(rule, &h, &mut capture_names)?;
    Ok(ParsedPattern {
        expr,
        capture_names,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::regex_ir::{compile_program, is_always_start_anchored, Inst};

    #[test]
    fn hir_and_program_cover_anchors_captures_bounds_and_limits() {
        let p = parse(0, r"\A/users/(?P<id>[0-9]+)/(?P<rest>.*)\z").unwrap();
        assert!(is_always_start_anchored(&p.expr));
        assert_eq!(
            p.capture_names,
            vec![None, Some("id".into()), Some("rest".into())]
        );
        let prog = compile_program(&p.expr, 1024).unwrap();
        assert!(prog.entry < prog.code.len());
        for &inst in &prog.code {
            match inst {
                Inst::Fail | Inst::Accept => {}
                Inst::Fork(a, b) => {
                    assert!(a < prog.code.len());
                    assert!(b < prog.code.len());
                }
                Inst::BeginPath(n) | Inst::EndPath(n) | Inst::Save(_, n) | Inst::Byte(_, _, n) => {
                    assert!(n < prog.code.len());
                }
            }
        }

        // Non-start-anchored patterns and alternation edge cases.
        for (pat, anchored) in [
            (r"^a|^b", true),
            (r"^a|b", false),
            (r"(^a)+", true),
            (r"(^a)*", false),
            (r"(^a){2,4}", true),
            (r"(^a){0,4}", false),
            (r"a^", false),
        ] {
            let parsed = parse(0, pat).unwrap();
            assert_eq!(is_always_start_anchored(&parsed.expr), anchored, "{pat}");
        }

        // Impossible repetition bounds fail cleanly without panic.
        let impossible = CoreExpr::Repeat(Box::new(CoreExpr::Class(1 << b'a')), 3, Some(1), true);
        let prog = compile_program(&impossible, 64).unwrap();
        assert!(prog.code.contains(&Inst::Fail));

        // Instruction budget is enforced strictly.
        assert!(compile_program(&p.expr, 3).is_none());

        // Non-ASCII and word boundaries are rejected cleanly.
        assert!(matches!(parse(0, "/café"), Err(Error::Invalid { .. })));
        assert!(matches!(
            parse(0, r"\bfoo\b"),
            Err(Error::Unsupported { .. })
        ));
    }
}
