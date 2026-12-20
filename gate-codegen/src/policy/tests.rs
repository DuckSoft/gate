use super::*;
use input::Expr::{All, Any, Claim as Is, Group};

const FIELDS: &[Claim] = &[
    Claim {
        name: "department",
        source: ClaimSource::UserInfo,
        kind: ClaimType::String,
        requires: &["profile"],
    },
    Claim {
        name: "teams",
        source: ClaimSource::IdToken,
        kind: ClaimType::StringList,
        requires: &[],
    },
];
const CLIENT: Client = Client {
    name: "company",
    group: Some("teams"),
    fields: FIELDS,
    scopes: &["profile"],
};
const POLICY: Binding = Binding {
    name: "finance",
    provider: Some(0),
};
const INPUT: NativeV1 = NativeV1 {
    id: 0,
    name: "finance",
    provider: "company",
    group: Some("teams"),
    condition: Condition::Require(All(&[
        Any(&[Group("ops"), Is("sub", "service-account")]),
        Is("department", "finance"),
    ])),
};

fn tape(expr: Expr) -> Result<Vec<Test>, String> {
    let input = NativeV1 {
        condition: Condition::Require(expr),
        ..INPUT
    };
    Ok(compile(&[CLIENT], &[POLICY], &[input])?
        .pop()
        .unwrap()
        .tests
        .unwrap())
}

#[test]
fn bindings_and_limits() {
    for bad in [
        NativeV1 { id: 1, ..INPUT },
        NativeV1 {
            name: "unknown",
            ..INPUT
        },
        NativeV1 {
            group: Some("department"),
            ..INPUT
        },
        NativeV1 {
            provider: "other",
            ..INPUT
        },
    ] {
        assert!(compile(&[CLIENT], &[POLICY], &[bad]).is_err());
    }
    assert!(compile(&[CLIENT], &[POLICY], &[]).is_err());
    assert!(compile(&[CLIENT], &[POLICY], &[INPUT, INPUT]).is_err());
    assert!(compile(
        &[CLIENT],
        &[Binding {
            provider: None,
            ..POLICY
        }],
        &[INPUT]
    )
    .is_err());
    assert!(compile(
        &[CLIENT],
        &[Binding {
            provider: Some(1),
            ..POLICY
        }],
        &[INPUT]
    )
    .is_err());
    assert!(compile(
        &[Client {
            scopes: &[],
            ..CLIENT
        }],
        &[POLICY],
        &[INPUT]
    )
    .is_err());
    assert!(compile(
        &[Client {
            fields: const { &[FIELDS[1], FIELDS[1]] },
            ..CLIENT
        }],
        &[POLICY],
        &[INPUT]
    )
    .is_err());
    assert!(tape(Any(&[])).is_err());
    assert!(tape(All(&[Is("sub", "ok"), Any(&[Is("missing", "v")])]))
        .unwrap_err()
        .contains("finance.oidc.allow.all[1].any[0].claim"));
    assert!(tape(Group("")).is_err());
    assert!(tape(Any(&[Group("x"); 256])).is_err());
    assert_eq!(tape(All(&[Group("x"); 255])).unwrap().len(), 255);
    let mut expr = Group("ops");
    for _ in 1..16 {
        expr = Any(Box::leak(Box::new([expr])));
    }
    assert_eq!(tape(expr).unwrap().len(), 1);
    assert!(tape(All(Box::leak(Box::new([expr])))).is_err());
}

#[test]
fn native_source_uses_the_validated_input_and_rust_string_adapter() {
    let emit = |expr| {
        let row = NativeV1 {
            condition: Condition::Require(expr),
            ..INPUT
        };
        generate(&[CLIENT], &[POLICY], &[row])
    };
    // Unused alternatives must still pass validation before emission.
    assert!(emit(Any(&[Group("ops"), Is("missing", "x")])).is_err());
    let source = emit(Any(&[All(&[Is("sub", "\"\\é🦀~")])])).unwrap();
    assert!(source.contains(r#"(0, 0) => _claims.subject("\"\\\u{e9}\u{1f980}~"),"#));
    // The largest accepted sibling list goes through the real writer.
    let wide = emit(All(&[Group("x"); 255])).unwrap();
    assert_eq!(wide.matches("_claims.contains(1, \"x\")").count(), 255);
    assert_eq!(wide.matches(" && ").count(), 254);
}

#[test]
fn membership_uses_each_providers_extraction_order() {
    let other = Client {
        name: "second",
        fields: const { &[FIELDS[1], FIELDS[0]] },
        ..CLIENT
    };
    let second = NativeV1 {
        id: 2,
        provider: "second",
        name: "two",
        ..INPUT
    };
    let rows = compile(
        &[CLIENT, other],
        &[
            POLICY,
            Binding {
                name: "forward",
                provider: None,
            },
            Binding {
                name: "two",
                provider: Some(1),
            },
        ],
        &[INPUT, second],
    )
    .unwrap();
    for (i, row) in rows.iter().enumerate() {
        let code = row.tests.as_ref().unwrap();
        assert_eq!(row.id, i * 2);
        assert_eq!(code[0].atom, Atom::Member(1 - i, "ops"));
        assert_eq!(code[1].atom, Atom::Subject("service-account"));
        assert_eq!(code[2].atom, Atom::Member(i, "finance"));
        assert_eq!(code[0].yes, Edge::Skip(1));
    }
}

#[test]
fn bounds_alone_cannot_validate_semantics() {
    let mut code = compile(&[CLIENT], &[POLICY], &[INPUT])
        .unwrap()
        .remove(0)
        .tests
        .unwrap();
    let original = code.clone();
    code[0].yes = Edge::Stop(true);
    assert!(validate(&code, 2).is_ok());
    let differs = (0..8).filter(|mask| {
        let decide = |tests: &[Test]| {
            run(tests, |a| {
                mask & (1 << original.iter().position(|t| t.atom == a).unwrap()) != 0
            })
        };
        decide(&code) != decide(&original)
    });
    assert_eq!(differs.count(), 2);
    code[0].yes = Edge::Skip(usize::MAX);
    assert!(validate(&code, 2).is_err());
    assert_eq!(run(&code, |_| true), None);
    code[0].yes = Edge::Skip(2);
    assert!(validate(&code, 2).is_err());
    assert!(validate(&original, 1).is_err());
    assert!(validate(&[], 2).is_err());
}

// Materialize a bounded, static test corpus with one to four leaves. Partition
// into every ordered forest with >=2 children, including repeated atoms.
fn trees(n: usize) -> Vec<Expr> {
    if n == 1 {
        return vec![Group("a"), Group("b"), Group("c")];
    }
    fn forests(left: usize, children: &mut Vec<Expr>, out: &mut Vec<Expr>) {
        if left == 0 {
            let xs = children.clone().leak();
            out.extend([All(xs), Any(xs)]);
            return;
        }
        for size in 1..=left - usize::from(children.is_empty()) {
            for expr in trees(size) {
                children.push(expr);
                forests(left - size, children, out);
                children.pop();
            }
        }
    }
    let mut out = Vec::new();
    forests(n, &mut Vec::new(), &mut out);
    out
}

#[test]
fn exhaustive_short_circuit_traces() {
    fn eval(e: &Expr, read: &mut impl FnMut(&'static str) -> bool) -> bool {
        match e {
            Group(v) => read(v),
            All(xs) => xs.iter().all(|x| eval(x, read)),
            Any(xs) => xs.iter().any(|x| eval(x, read)),
            Is(..) => unreachable!(),
        }
    }
    let mut comparisons = 0;
    for e in (1..=4).flat_map(trees) {
        let code = tape(e).unwrap();
        for bits in 0..8 {
            let truth = |value: &str| bits & (1 << (value.as_bytes()[0] - b'a')) != 0;
            let mut source = Vec::new();
            let want = eval(&e, &mut |v| {
                source.push(v);
                truth(v)
            });
            let mut trace = Vec::new();
            let got = run(&code, |atom| {
                let Atom::Member(1, v) = atom else {
                    panic!("unexpected atom")
                };
                trace.push(v);
                truth(v)
            });
            assert_eq!(got, Some(want));
            assert_eq!(trace, source);
            comparisons += 1;
        }
    }
    assert_eq!(comparisons, 42504);
}

#[test]
fn single_pass_resolve_returns_typed_ids_and_slots() {
    let other = Client {
        name: "second",
        fields: const { &[FIELDS[1], FIELDS[0]] },
        ..CLIENT
    };
    let second = NativeV1 {
        id: 2,
        provider: "second",
        name: "two",
        ..INPUT
    };
    let resolved = resolve(
        &[CLIENT, other],
        &[
            POLICY,
            Binding {
                name: "forward",
                provider: None,
            },
            Binding {
                name: "two",
                provider: Some(1),
            },
        ],
        &[INPUT, second],
    )
    .unwrap();
    assert_eq!(resolved.len(), 2);
    assert_eq!(resolved[0].id, PolicyId(0));
    assert_eq!(resolved[0].provider, ProviderId(0));
    assert_eq!(resolved[1].id, PolicyId(2));
    assert_eq!(resolved[1].provider, ProviderId(1));
    assert_eq!(
        resolved[0].condition,
        ResolvedCondition::Require(ResolvedExpr::Both(
            Box::new(ResolvedExpr::Either(
                Box::new(ResolvedExpr::Atom(ResolvedAtom::Member(
                    ClaimSlot(1),
                    "ops"
                ))),
                Box::new(ResolvedExpr::Atom(ResolvedAtom::Subject("service-account"))),
            )),
            Box::new(ResolvedExpr::Atom(ResolvedAtom::Member(
                ClaimSlot(0),
                "finance"
            ))),
        ))
    );
    assert_eq!(
        resolved[1].condition,
        ResolvedCondition::Require(ResolvedExpr::Both(
            Box::new(ResolvedExpr::Either(
                Box::new(ResolvedExpr::Atom(ResolvedAtom::Member(
                    ClaimSlot(0),
                    "ops"
                ))),
                Box::new(ResolvedExpr::Atom(ResolvedAtom::Subject("service-account"))),
            )),
            Box::new(ResolvedExpr::Atom(ResolvedAtom::Member(
                ClaimSlot(1),
                "finance"
            ))),
        ))
    );
}
