mod export;
use super::*;
use crate::{compile_host, machine as routes, template, tests::reference, HostInput, Kind::*};
use regex::Regex as Re;
use std::{fmt::Write, fs, process::Command};

#[test]
fn shared_byte_runs_stop_at_gaps_and_route_changes() {
    let mut bytes = 33..127;
    assert!(!interval::restrict(&mut bytes, 64, 80));
    assert_eq!(bytes, 33..64);
    assert!(interval::restrict(&mut bytes, 0, u8::MAX));
    assert_eq!(bytes, 33..64);
    let mut next = [3; crate::ALPHABET];
    assert_eq!(interval::route_end(&bytes, &next), 64);
    next[38] = 4;
    assert_eq!(interval::route_end(&bytes, &next), 38);
    assert!(interval::restrict(&mut bytes, 33, 33));
    assert_eq!(interval::route_end(&bytes, &next), 34);
}

#[test]
fn dense_scan_charges_through_the_first_change_and_propagates_errors() {
    let mut bytes = 33..127;
    let mut budget = Budget::new();
    interval::dense(&mut bytes, |b| -> Result<bool> {
        budget.spend(1)?;
        Ok(b != 38)
    })
    .unwrap();
    assert_eq!(bytes, 33..38);
    assert_eq!(budget.work, WORK - 5);

    budget.work = 1;
    assert!(interval::dense(&mut bytes, |_| budget.spend(1).map(|()| true)).is_err());
    assert_eq!(bytes, 33..38);
    assert_eq!(budget.work, 0);
    let mut singleton = 254..255;
    interval::dense::<()>(&mut singleton, |_| unreachable!()).unwrap();
    assert_eq!(singleton, 254..255);
}

#[test]
fn live_cursor_finds_every_subsequence_in_order() {
    let source = [1, 3, 5, 7, 11, 13];
    for mask in 0..1 << source.len() {
        let mut cursor = 0;
        for (index, &id) in source.iter().enumerate() {
            if mask & (1 << index) != 0 {
                cursor = live::seek(&source, cursor, id);
                assert_eq!(cursor, index);
            }
        }
    }
}

#[test]
fn live_winners_survive_cycles_and_duplicate_predecessors() {
    let pred = vec![vec![1, 2, 2], vec![0], vec![1], vec![3]];
    let mut sets = vec![vec![]; pred.len()];
    let mut budget = Budget::new();
    live::propagate(&pred, &mut sets, 0, &[0, 0], &mut budget).unwrap();
    assert_eq!(sets, [vec![0], vec![0], vec![0], vec![]]);
    assert_eq!(budget.bytes, MEMORY - 3 * size_of::<usize>());
    assert_eq!(budget.work, WORK - 8);
    live::propagate(&pred, &mut sets, 2, &[2, 3], &mut budget).unwrap();
    assert_eq!(sets, [vec![0, 2], vec![0, 2], vec![0, 2], vec![2]]);
    for (bytes, work) in [(0, WORK), (MEMORY, 0)] {
        let mut budget = Budget { bytes, work };
        assert!(live::propagate(&pred, &mut sets, 3, &[0], &mut budget).is_err());
        assert_eq!(sets[0], [0, 2]);
    }
}

#[test]
fn route_projection_observes_only_winners_and_canonical_bytes() {
    let mut tagged = Row {
        count: 1,
        finish: Finish {
            winner: Some(3),
            values: vec![Source::Old(0), Source::Boundary],
        },
        edges: [Edge::default(); WIDTH],
    };
    tagged.edges[0].op = 1;
    let mut plain = State {
        winner: Some(3),
        next: [0; crate::ALPHABET],
    };
    let valid = |other| crate::simulation::check(std::slice::from_ref(&tagged), &[other], &[0]);
    plain.next[FIRST - 1] = 1;
    plain.next[FIRST + WIDTH] = 1;
    assert!(valid(plain.clone()));
    for k in [FIRST, FIRST + WIDTH - 1] {
        let mut changed = plain.clone();
        changed.next[k] = 1;
        assert!(!valid(changed));
    }
    plain.winner = None;
    assert!(!valid(plain));
}

#[test]
fn quotient_observes_transfer_labels_and_eof_operands() {
    let row = Row {
        count: 1,
        finish: Finish {
            winner: Some(0),
            values: vec![Source::Old(0), Source::Boundary],
        },
        edges: [Edge::default(); WIDTH],
    };
    let valid = |other| crate::simulation::check(std::slice::from_ref(&row), &[other], &[0]);
    assert!(valid(row.clone()));
    let mut changed = row.clone();
    changed.edges[WIDTH - 1].op = 1;
    assert!(!valid(changed));
    let mut changed = row.clone();
    changed.finish.values[0] = Source::Unset;
    assert!(!valid(changed));
    let mut changed = row.clone();
    changed.count = 2;
    assert!(!valid(changed));
}

fn pattern(s: &str) -> Rule<'_> {
    Rule {
        kind: Regex,
        path: s,
        exclude: &[],
        template: None,
    }
}

fn pattern_with<'a>(s: &'a str, template: &'a str) -> Rule<'a> {
    Rule {
        template: Some(template),
        ..pattern(s)
    }
}

fn run(graph: &Graph, path: &str) -> Option<(u32, Vec<usize>)> {
    let mut s = 0;
    let mut regs = vec![];
    let apply = |op: &[Source], bank: &[usize], boundary: usize| {
        op.iter()
            .map(|v| match *v {
                Source::Old(i) => bank[i],
                Source::Unset => 0,
                Source::Boundary => boundary + 1,
            })
            .collect::<Vec<_>>()
    };
    for (i, b) in path.bytes().enumerate() {
        if graph.terminal(s) {
            break;
        }
        let e = graph.rows[s].edges[b as usize - FIRST];
        regs = apply(&graph.ops[e.op], &regs, i);
        s = e.to;
    }
    let finish = &graph.rows[s].finish;
    Some((finish.winner?, apply(&finish.values, &regs, path.len())))
}

fn inputs() -> Vec<String> {
    fn extend(cases: &mut Vec<String>, prefix: String, n: usize) {
        cases.push(prefix.clone());
        if n > 0 {
            for suffix in ["a", "b", "/"] {
                extend(cases, format!("{prefix}{suffix}"), n - 1);
            }
        }
    }
    let mut cases = vec![String::new()];
    extend(&mut cases, "/".into(), 6);
    for s in [
        "/abc",
        "/abx",
        "/ap",
        "/ap/",
        "/ap/x",
        "/api/x",
        "/api/pass",
        "/cache/files/a/b.json",
        "/v12/doc/x",
        "/%C3%A9",
        "/zzabq",
        "/foo/bar",
        "/xyz",
        "/AbA",
        "/123",
        "/doc/",
        "/a$1",
        "/ababbb",
    ] {
        cases.push(s.into());
    }
    cases.push(format!("/v9/doc/{}", "x".repeat(8192)));
    cases
}

fn expected(re: &Re, groups: &[usize], path: &str) -> Vec<usize> {
    let captures = re.captures(path).unwrap();
    groups
        .iter()
        .flat_map(|&g| {
            captures
                .get(g)
                .map_or([0, 0], |m| [m.start() + 1, m.end() + 1])
        })
        .collect()
}

#[test]
fn ordered_search_matches_regex_before_and_after_reduction() {
    let cases = inputs();
    for pat in [
        "^/(a)?(b*)$",
        "^/(a*?)(a*)$",
        "^/(a*)(a*)$",
        "^/(?:a(b)?)+$",
        "(ab)",
        "$",
        "^()$",
        "^/(abc|a)",
        "^/(a|abc)",
        "^/(?:x(a)|y(b))/.*$",
        "^/(a)?[ab]*$",
        "(a*)(b+)?",
        "(a?)*",
        "((a*)*?)b",
        "(a|()|b)*",
        "((a|b){1,3})+?",
        "(?i)^(/cache/files.*)(/.*)",
        "^/v[0-9]+(/doc/.*)",
        "(?m:^(/.+?)$)",
        "(?Rm)^(/.*)$",
        "(?P<id>a*)/(.*)",
        r"(\w+?)(?:/|$)",
        "(?:ab|(a+?))+(b*)",
        "^(a)?$",
        "((a?)*)",
        "(a|b)*?(a|$)",
        "b(a?)|a(ab)",
    ] {
        let re = Re::new(pat).unwrap();
        let rules = [pattern_with(pat, "$0$1$2$3$4")];
        let plans = template::compile(&rules).unwrap();
        let mut budget = Budget::new();
        let raw = build::machine(&routes(&rules).unwrap(), &rules, &plans, &mut budget)
            .unwrap()
            .unwrap()
            .verify(&plans)
            .unwrap();
        sharing::compare(&raw.graph);
        let oracle = |p: &str| {
            re.is_match(p)
                .then(|| (0, expected(&re, &plans[0].as_ref().unwrap().groups, p)))
        };
        for path in &cases {
            assert_eq!(run(&raw.graph, path), oracle(path), "raw {pat} on {path:?}");
        }
        let graph = reduce::reduce(raw, &plans, &mut budget).unwrap();
        assert_eq!(verify::check(&graph, &rules, &plans), Ok(()), "{pat}");
        for path in &cases {
            assert_eq!(run(&graph, path), oracle(path), "reduced {pat} on {path:?}");
        }
    }
}

#[test]
fn equal_route_successors_can_have_different_captures() {
    // Every two-byte suffix wins the same rule. Overlapping ranges still
    // change the winning branch, including at both ends of the alphabet.
    let pat = r"^/(?:([!a-cx-z~])|([0-9b-y])|(.))(?:(\d)|([^0-9]))$";
    let re = Re::new(pat).unwrap();
    let rules = [pattern_with(pat, "$1$2$3$4$5")];
    let plans = template::compile(&rules).unwrap();
    let groups = &plans[0].as_ref().unwrap().groups;
    let mut budget = Budget::new();
    let raw = build::machine(&routes(&rules).unwrap(), &rules, &plans, &mut budget)
        .unwrap()
        .unwrap()
        .verify(&plans)
        .unwrap();
    let graph = reduce::reduce(raw, &plans, &mut budget).unwrap();
    verify::check(&graph, &rules, &plans).unwrap();
    for a in FIRST..FIRST + WIDTH {
        for b in FIRST..FIRST + WIDTH {
            let bytes = [b'/', a as u8, b as u8];
            let p = std::str::from_utf8(&bytes).unwrap();
            assert_eq!(run(&graph, p), Some((0, expected(&re, groups, p))), "{p:?}");
        }
    }
}

#[test]
fn skipped_plans_preserve_route_ids_and_capture_slots() {
    let rules = [
        pattern("^/n$"),
        pattern_with("^/(x)$", "$$1"),
        pattern_with("^/(a)(?P<last>b)$", "$last$1$2"),
        pattern_with("^/(ab)$", "$1"),
    ];
    let plans = template::compile(&rules).unwrap();
    assert_eq!(plans[2].as_ref().unwrap().groups, [2, 1]);
    let dfa = routes(&rules).unwrap();
    let mut budget = Budget::new();
    let raw = build::machine(&dfa, &rules, &plans, &mut budget)
        .unwrap()
        .unwrap()
        .verify(&plans)
        .unwrap();
    let check = |graph: &Graph| {
        assert_eq!(run(graph, "/n"), Some((0, vec![])));
        assert_eq!(run(graph, "/x"), Some((1, vec![])));
        // Registers store byte offsets plus one. The last rule is shadowed.
        assert_eq!(run(graph, "/ab"), Some((2, vec![3, 4, 2, 3])));
    };
    check(&raw.graph);
    check(&reduce::reduce(raw, &plans, &mut budget).unwrap());
}

#[test]
fn replacement_only_or_unreachable_keeps_plain_body() {
    let rules = [pattern_with(".*", "$$1$no"), pattern_with("^/(a)$", "$1")];
    let c = compile_host(HostInput {
        routes: &rules,
        table_prefixes: &[],
    })
    .unwrap();
    assert!(!c.tagged);
    assert_eq!(c.body, crate::compile(&rules, &[]).unwrap());
    assert!(c.plans[0].as_ref().unwrap().groups.is_empty());
}

#[test]
fn emitted_backends_preserve_absolute_ranges_and_priority() {
    let rules = [
        Rule {
            kind: Prefix,
            path: "/",
            exclude: &["/xyz"],
            template: None,
        },
        Rule {
            kind: Exact,
            path: "/ab",
            exclude: &[],
            template: None,
        },
        Rule {
            exclude: &["/abc"],
            ..pattern_with("^/(a)[b-z]*$", "$0$1")
        },
        pattern_with(r"^(/ap)(/.*)$", "$2$1$0"),
        pattern_with(r"^/(?:ap|api)/(?P<item>.*)$", "$item$0"),
        pattern_with("(?i)^(/cache/files.*)(/.*)", "$1"),
        pattern_with("^/v[0-9]+(/doc/.*)", "$1"),
        pattern_with("b(a?)", "$1$0"),
        pattern_with("a", "$0"),
        pattern_with("^/(a)?(/?)(a*)$", "$1$2$3"),
    ];
    let select = reference(&rules);
    let plans = template::compile(&rules).unwrap();
    let mut budget = Budget::new();
    let raw = build::machine(&routes(&rules).unwrap(), &rules, &plans, &mut budget)
        .unwrap()
        .unwrap()
        .verify(&plans)
        .unwrap();
    sharing::compare(&raw.graph);
    let groups: Vec<_> = plans
        .iter()
        .map(|t| t.as_ref().map_or(0, |p| p.groups.len()))
        .collect();
    export::graph("host", "raw", &raw.graph, &groups);
    let reduced = reduce::reduce(raw, &plans, &mut budget).unwrap();
    export::graph("host", "reduced", &reduced, &groups);
    verify::check(&reduced, &rules, &plans).unwrap();
    let regexes: Vec<_> = rules
        .iter()
        .map(|r| (r.kind == Regex).then(|| Re::new(r.path).unwrap()))
        .collect();
    let mut cases = String::new();
    for path in inputs() {
        let (id, spans) = select(&path).map_or((-1, vec![]), |id| {
            let k = id as usize;
            let offsets = plans[k].as_ref().map_or(vec![], |p| {
                expected(regexes[k].as_ref().unwrap(), &p.groups, &path)
            });
            (id as i64, offsets)
        });
        writeln!(cases, "{id} {spans:?}\t{path}").unwrap();
    }
    check_emitted("host", &cases, |hints| {
        let input = HostInput {
            routes: &rules,
            table_prefixes: hints,
        };
        let c = compile_host(input).unwrap();
        assert!(c.tagged);
        assert_eq!(c.body, compile_host(input).unwrap().body);
        c.body
    });
}

// Every pair of assignments over two old cells, missing, and the current
// boundary is one byte class. A self-loop exercises simultaneous reads,
// writes, and unchanged slots with a different register history each time.
#[test]
fn emitted_register_programs_compose_across_handoffs() {
    use Source::*;
    let operands = [Unset, Boundary, Old(0), Old(1)];
    let mut ops: Vec<Arc<[Source]>> = vec![Arc::from([Boundary, Unset])];
    let mut edges = [Edge { to: 1, op: 0 }; WIDTH];
    for a in operands {
        for b in operands {
            let byte = b'a' as usize + ops.len() - 1;
            edges[byte - FIRST].op = ops.len();
            ops.push(Arc::from([a, b]));
        }
    }
    let g = Graph {
        ops,
        rows: vec![
            Row {
                count: 0,
                finish: Finish {
                    winner: None,
                    values: vec![],
                },
                edges: [Edge { to: 1, op: 0 }; WIDTH],
            },
            Row {
                count: 2,
                finish: Finish {
                    winner: Some(0),
                    values: vec![Old(0), Old(0), Old(1), Old(1)],
                },
                edges,
            },
        ],
    };
    let mut cases = String::new();
    for prefix in ["/", "/ap/"] {
        for a in 'a'..='p' {
            for b in 'a'..='p' {
                for c in 'a'..='p' {
                    let path = format!("{prefix}{a}{b}{c}");
                    let (id, spans) = run(&g, &path).unwrap();
                    writeln!(cases, "{id} {spans:?}\t{path}").unwrap();
                }
            }
        }
    }
    let plans = [Some(Template {
        groups: vec![1, 2],
        pieces: vec![],
    })];
    let g = g.verify(&plans).unwrap();
    export::graph("moves", "raw", &g, &[2]);
    check_emitted("moves", &cases, |hints| emit::render(&g, hints).unwrap());
}

// Two route-equivalent terminal states. Cell 3 is dead, cells 0 and 1
// agree, and cell 2 is always missing. The end of group 0 uses the full
// path length even when the emitted selector returns after its first byte.
#[test]
#[ignore = "manual TDFA certificate fixture"]
fn emitted_quotient_preserves_end_and_missing() {
    use Source::*;
    let mut edges = [Edge { to: 1, op: 0 }; WIDTH];
    edges[b'/' as usize - FIRST].to = 2;
    let terminal = |to| Row {
        count: 4,
        finish: Finish {
            winner: Some(0),
            values: vec![Old(0), Boundary, Old(1), Old(1), Old(2), Old(2)],
        },
        edges: [Edge { to, op: 1 }; WIDTH],
    };
    let graph = Graph {
        rows: vec![
            Row {
                count: 0,
                finish: Finish {
                    winner: None,
                    values: vec![],
                },
                edges,
            },
            terminal(1),
            terminal(2),
        ],
        ops: vec![
            Arc::from([Boundary, Boundary, Unset, Boundary]),
            Arc::from([Old(0), Old(1), Old(2), Old(3)]),
        ],
    };
    let plans = [Some(Template {
        groups: vec![1, 2, 3],
        pieces: vec![],
    })];
    export::graph("quotient", "raw", &graph, &[3]);
    let raw = build::Raw {
        graph,
        route: vec![0, 1, 1],
    }
    .verify(&plans)
    .unwrap();
    let reduced = reduce::reduce(raw, &plans, &mut Budget::new()).unwrap();
    assert_eq!(reduced.rows.len(), 2);
    assert_eq!(reduced.rows[1].count, 1);
    export::graph("quotient", "reduced", &reduced, &[3]);
    check_emitted(
        "quotient",
        "0 [1, 2, 1, 1, 0, 0]\t/\n0 [1, 8, 1, 1, 0, 0]\t/ap/abc\n",
        |hints| emit::render(&reduced, hints).unwrap(),
    );
}

fn check_emitted(name: &str, cases: &str, generate: impl Fn(&[&str]) -> String) {
    let mut src = String::from(
        r#"
        struct RouteId(u32);
        struct Spans(Vec<usize>);
        impl Spans {fn new(pairs:&[(usize,usize)])->Self{Self(pairs.iter().flat_map(|&(a,b)|[a,b]).collect())}}
    "#,
    );
    for (backend, hints) in [
        ("native", &[][..]),
        ("mixed", &["/ap", "/cache", "/ap/nested"][..]),
        ("table_only", &["/"][..]),
    ] {
        let body = generate(hints);
        export::body(name, backend, &body);
        writeln!(
            src,
            "fn {backend}(path:&[u8])->Option<(RouteId,Spans)>{{{body}}}"
        )
        .unwrap();
    }
    src.push_str(
        r#"
        fn main(){
            for case in include_str!("cases").lines() {
                let (expected,path)=case.split_once('\t').unwrap();
                for f in [native,mixed,table_only] {
                    let (id,v)=f(path.as_bytes()).map_or((-1,vec![]),|(id,s)|(id.0 as i64,s.0));
                    assert_eq!(format!("{id} {v:?}"),expected,"{path}");
                }
            }
        }
    "#,
    );
    let dir = std::env::temp_dir().join(format!("gate-tdfa-{name}-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    fs::write(dir.join("probe.rs"), src).unwrap();
    fs::write(dir.join("cases"), cases).unwrap();
    assert!(Command::new("rustc")
        .current_dir(&dir)
        .args(["--edition=2021", "probe.rs"])
        .status()
        .unwrap()
        .success());
    assert!(Command::new(dir.join("probe")).status().unwrap().success());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn checker_finds_observable_faults_and_returns_real_witnesses() {
    let rules = [pattern_with("(?i)^(/cache/files.*)(/.*)", "$1")];
    let plans = template::compile(&rules).unwrap();
    let mut budget = Budget::new();
    let g = build::machine(&routes(&rules).unwrap(), &rules, &plans, &mut budget)
        .unwrap()
        .unwrap()
        .verify(&plans)
        .unwrap();
    let mut g = reduce::reduce(g, &plans, &mut budget).unwrap().into_inner();
    let s = b"/cache/files/"
        .iter()
        .fold(0, |s, &b| g.rows[s].edges[b as usize - FIRST].to);
    assert!(!g.terminal(s));
    let original = g.rows[s].clone();
    let original_op = g.ops.len();
    let re = Re::new(r"(?i)^(/cache/files.*)(/.*)").unwrap();
    for fault in 0..4 {
        g.rows[s] = original.clone();
        g.ops.truncate(original_op);
        match fault {
            0 => g.rows[s].finish.values[1] = g.rows[s].finish.values[0],
            1 => g.rows[s].finish.winner = None,
            2 => {
                // A premature return is equivalent to freezing the bank.
                g.ops.push((0..g.rows[s].count).map(Source::Old).collect());
                g.rows[s].edges.fill(Edge {
                    to: s,
                    op: original_op,
                });
            }
            _ => {
                let e = &mut g.rows[s].edges[b'a' as usize - FIRST];
                let mut op = g.ops[e.op].to_vec();
                op.fill(Source::Boundary);
                g.ops.push(op.into());
                e.op = original_op;
            }
        }
        let p = verify::check(&g, &rules, &plans).unwrap_err();
        assert_ne!(
            run(&g, &p),
            Some((0, expected(&re, &[1], &p))),
            "fault {fault}, {p}"
        );
    }
}

#[test]
fn budgets_fail_closed_before_emission() {
    let rules = [pattern_with("^/(a)?b+$", "$1")];
    let plans = template::compile(&rules).unwrap();
    let dfa = routes(&rules).unwrap();
    for mut budget in [
        Budget {
            bytes: 1,
            work: WORK,
        },
        Budget {
            bytes: MEMORY,
            work: 1,
        },
    ] {
        assert!(matches!(
            build::machine(&dfa, &rules, &plans, &mut budget),
            Err(Error::Automaton { .. })
        ));
    }
    for n in [256, 257] {
        let pattern_text = "(a)".repeat(n);
        let template_text = (1..=n).map(|k| format!("${k}")).collect::<String>();
        let result = template::compile(&[pattern_with(&pattern_text, &template_text)]);
        assert_eq!(result.is_ok(), n == 256);
    }
}

#[test]
fn singleton_route_projection_needs_no_refinement() {
    let rules = [pattern_with("^/(a{1500})$", "$1")];
    let plans = template::compile(&rules).unwrap();
    let mut budget = Budget::new();
    let raw = build::machine(&routes(&rules).unwrap(), &rules, &plans, &mut budget)
        .unwrap()
        .unwrap()
        .verify(&plans)
        .unwrap();
    let n = raw.graph.rows.len();
    let graph = reduce::reduce(raw, &plans, &mut budget).unwrap();
    assert_eq!(n, graph.rows.len());
    for k in [1499, 1500, 1501] {
        let p = format!("/{}", "a".repeat(k));
        assert_eq!(run(&graph, &p), (k == 1500).then_some((0, vec![2, 1502])));
    }
}

#[test]
fn interrupted_refinement_cannot_merge_two_different_empty_captures() {
    // A and B appear identical until a split separates C and D.
    // A -> C -> C preserves x. B -> D -> D refreshes it on D's loop.
    let row = |to, op| Row {
        count: 1,
        finish: Finish {
            winner: Some(0),
            values: vec![Source::Old(0); 2],
        },
        edges: [Edge { to, op }; WIDTH],
    };
    let graph = || {
        let mut root = Row {
            count: 0,
            finish: Finish {
                winner: None,
                values: vec![],
            },
            edges: [Edge { to: 2, op: 1 }; WIDTH],
        };
        root.edges[b'a' as usize - FIRST].to = 1;
        Graph {
            rows: vec![root, row(3, 0), row(4, 0), row(3, 0), row(4, 1)],
            ops: vec![Arc::from([Source::Old(0)]), Arc::from([Source::Boundary])],
        }
    };
    for work in [0, 2 * 5 + 4 * (WIDTH + 2), WORK] {
        let g = control::reduce(
            graph(),
            vec![0, 1, 1, 1, 1],
            &mut Budget {
                work,
                bytes: MEMORY,
            },
        )
        .unwrap();
        assert_eq!(g.rows.len(), if work == WORK { 4 } else { 5 });
        // Encoded endpoints are the byte offsets plus one.
        assert_eq!(run(&g, "bba"), Some((0, vec![3, 3])));
        assert_eq!(run(&g, "aba"), Some((0, vec![1, 1])));
    }
}

#[test]
fn checked_graph_rejects_malformed_graphs_without_panicking() {
    use Source::*;
    let plans = [Some(Template {
        groups: vec![1],
        pieces: vec![],
    })];
    // Empty graph is rejected.
    let empty = Graph {
        rows: vec![],
        ops: vec![],
    };
    assert!(empty.verify(&plans).is_err());

    let valid_row = Row {
        count: 0,
        finish: Finish {
            winner: None,
            values: vec![],
        },
        edges: [Edge { to: 0, op: 0 }; WIDTH],
    };
    let ops = vec![Arc::from([] as [Source; 0])];

    // Non-zero root register count is rejected.
    let mut bad_root = valid_row.clone();
    bad_root.count = 1;
    assert!(Graph {
        rows: vec![bad_root],
        ops: ops.clone(),
    }
    .verify(&plans)
    .is_err());

    // Out-of-range transition target is rejected without panicking.
    let mut bad_target = valid_row.clone();
    bad_target.edges[0].to = 99;
    assert!(Graph {
        rows: vec![bad_target],
        ops: ops.clone(),
    }
    .verify(&plans)
    .is_err());

    // Out-of-range register slot in EOF finish operands is rejected.
    let mut bad_slot = valid_row.clone();
    bad_slot.finish = Finish {
        winner: Some(0),
        values: vec![Old(0), Boundary],
    };
    assert!(Graph {
        rows: vec![bad_slot],
        ops: ops.clone(),
    }
    .verify(&plans)
    .is_err());

    // Valid graph succeeds.
    assert!(Graph {
        rows: vec![valid_row],
        ops,
    }
    .verify(&plans)
    .is_ok());
}
