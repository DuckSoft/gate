//! Safe Rust lowering. Both backends use 0 for an unset endpoint and
//! offset + 1 for a present one. After consuming a byte, i already encodes
//! its starting boundary. An EOF operand always uses the full path length.
use super::{limit, Edge, Finish, Graph, Result, Source, FIRST, WIDTH};
use crate::{
    emit::{SOURCE_LIMIT, TABLE_CELL_LIMIT},
    plan::{partition, Location},
    Error,
};
use std::{
    collections::{BTreeMap, BTreeSet, HashMap},
    fmt::Write,
};

const TABLE_BYTES: usize = 32 << 20;
type Loc = Location<WIDTH>;

fn operand(x: Source, boundary: &str) -> String {
    match x {
        Source::Unset => "0".into(),
        Source::Boundary => boundary.into(),
        Source::Old(j) => format!("r[{j}]"),
    }
}

fn answer(f: &Finish) -> String {
    let Some(id) = f.winner else {
        return "None".into();
    };
    let mut s = format!("Some((RouteId({id}), Spans::new(&[");
    for pair in f.values.as_chunks::<2>().0 {
        write!(
            s,
            "({},{}),",
            operand(pair[0], "path.len()+1"),
            operand(pair[1], "path.len()+1")
        )
        .unwrap();
    }
    s.push_str("])))");
    s
}

// Rust destructuring assignment evaluates the tuple before mutating the
// bank. Omit unchanged cells, never a clear or a copy from another slot.
fn parallel(src: &mut String, op: &[Source]) {
    let mut lhs = String::new();
    let mut rhs = String::new();
    for (j, &v) in op.iter().enumerate() {
        if v != Source::Old(j) {
            write!(lhs, "r[{j}],").unwrap();
            write!(rhs, "{},", operand(v, "i")).unwrap();
        }
    }
    if !lhs.is_empty() {
        writeln!(src, "({lhs})=({rhs});").unwrap();
    }
}

fn edge(graph: &Graph, loc: &Loc, b: usize) -> Edge {
    Edge {
        to: loc.next[b],
        op: graph.rows[loc.base].edges[b].op,
    }
}

fn table(graph: &Graph, locs: &[Loc], bank: usize, src: &mut String) -> Result<Vec<usize>> {
    let mut index = vec![usize::MAX; locs.len()];
    let mut table = Vec::new();
    for (i, loc) in locs.iter().enumerate().filter(|(_, l)| l.table) {
        index[i] = table.len();
        table.push(loc);
    }
    if table.is_empty() {
        return Ok(index);
    }
    // Compare columns without materializing a second dense transition table.
    let mut reps = vec![];
    let mut class = [0u8; 128];
    for b in 0..WIDTH {
        let c = reps
            .iter()
            .position(|&k| table.iter().all(|l| edge(graph, l, k) == edge(graph, l, b)))
            .unwrap_or_else(|| {
                reps.push(b);
                reps.len() - 1
            });
        class[FIRST + b] = c as u8;
    }
    let width = reps.len();
    let cells = table.len() * (width + 1);
    if cells > TABLE_CELL_LIMIT {
        return Err(Error::TableTooLarge {
            states: table.len(),
            classes: width,
            limit: TABLE_CELL_LIMIT,
        });
    }
    let mut bytes = 128 + cells * 8;
    let mut programs = vec![];
    let mut ids = HashMap::new();
    let mut finishes = vec![];
    let mut answers = HashMap::new();
    let mut ends = vec![];
    writeln!(
        src,
        "static CLASS:[u8;128]={class:?};\nstatic DATA:[(u32,u32);{}]=[",
        width * table.len()
    )
    .unwrap();
    for loc in &table {
        let finish = &graph.rows[loc.base].finish;
        let id = *answers.entry(finish).or_insert_with(|| {
            finishes.push(answer(finish));
            bytes += finishes.last().unwrap().len();
            finishes.len() - 1
        });
        ends.push((id, graph.terminal(loc.base)));
        for &b in &reps {
            let e = edge(graph, loc, b);
            let op = *ids.entry(e.op).or_insert_with(|| {
                let mut values: Vec<_> = graph.ops[e.op]
                    .iter()
                    .map(|x| match x {
                        Source::Unset => 0,
                        Source::Boundary => 1,
                        Source::Old(i) => i + 2,
                    })
                    .collect();
                if values.iter().enumerate().all(|(j, &v)| v == j + 2) {
                    values.clear();
                }
                bytes += 16 + 2 * values.len();
                programs.push(values);
                programs.len() - 1
            });
            if bytes > TABLE_BYTES {
                return Err(limit("tagged table bytes", TABLE_BYTES));
            }
            assert_ne!(index[e.to], usize::MAX);
            write!(src, "({},{}),", index[e.to], op).unwrap();
        }
        for b in 0..WIDTH {
            assert_eq!(
                edge(graph, loc, b),
                edge(graph, loc, reps[class[FIRST + b] as usize])
            );
        }
        src.push('\n');
    }
    writeln!(src, "];\nstatic ENDS:[(u32,bool);{}]={ends:?};", ends.len()).unwrap();
    src.push_str("static OPS:&[&[u16]]=&[\n");
    for op in programs {
        writeln!(src, "&{op:?},").unwrap();
    }
    writeln!(src,r#"];
fn table(path:&[u8], mut i:usize, mut row:usize, r:&mut [usize;{bank}]) -> Option<(RouteId,Spans)> {{
    let mut scratch=[0usize;{bank}];
    loop {{
        let (answer,terminal)=ENDS[row];
        if terminal || i==path.len() {{
            return match answer {{"#).unwrap();
    for (i, a) in finishes.iter().enumerate() {
        writeln!(src, "{i}=>{a},").unwrap();
    }
    writeln!(
        src,
        r#"_=>unreachable!(),
            }};
        }}
        let (dest,op)=DATA[row*{width}+CLASS[path[i] as usize] as usize];
        i+=1;
        row=dest as usize;
        let program=OPS[op as usize];
        if program.is_empty() {{ continue; }}
        for (dst,&v) in scratch.iter_mut().zip(program) {{
            *dst=match v {{0=>0,1=>i,k=>r[k as usize-2]}};
        }}
        r[..program.len()].copy_from_slice(&scratch[..program.len()]);
    }}
}}"#
    )
    .unwrap();
    Ok(index)
}

// Inline the same single-entry chains as the plain generator. Only a loop,
// shared row or depth boundary needs another pass through the dispatcher.
struct Native<'a> {
    graph: &'a Graph,
    locs: &'a [Loc],
    ids: &'a [usize],
    shared: Vec<bool>,
    pending: BTreeSet<usize>,
    base: usize,
}

impl Native<'_> {
    fn block(&mut self, src: &mut String, i: usize, depth: usize) -> Result<()> {
        let graph = self.graph;
        let loc = &self.locs[i];
        if src.len() - self.base > SOURCE_LIMIT {
            return Err(Error::NativeTooLarge {
                states: self.locs.iter().filter(|l| !l.table).count(),
                limit: SOURCE_LIMIT,
            });
        }
        let result = answer(&graph.rows[loc.base].finish);
        if graph.terminal(loc.base) {
            writeln!(src, "return {result};").unwrap();
            return Ok(());
        }
        writeln!(
            src,
            "let Some(&b)=path.get(i) else {{return {result}}}; i+=1; match b {{"
        )
        .unwrap();
        let mut groups = BTreeMap::<Edge, Vec<usize>>::new();
        for b in 0..WIDTH {
            groups
                .entry(edge(graph, loc, b))
                .or_default()
                .push(FIRST + b);
        }
        let fallback = *groups.iter().max_by_key(|(_, v)| v.len()).unwrap().0;
        groups.remove(&fallback);
        for (e, keys) in groups.into_iter().chain([(fallback, vec![])]) {
            if keys.is_empty() {
                src.push('_');
            } else {
                crate::emit::ranges(src, &keys);
            }
            src.push_str("=>{\n");
            parallel(src, &graph.ops[e.op]);
            let target = &self.locs[e.to];
            if target.table {
                writeln!(src, "return table(path,i,{},&mut r);", self.ids[e.to]).unwrap();
            } else if graph.terminal(target.base) {
                writeln!(src, "return {};", answer(&graph.rows[target.base].finish)).unwrap();
            } else if self.shared[e.to] || depth >= 12 {
                self.pending.insert(e.to);
                writeln!(src, "state={}; continue;", e.to).unwrap();
            } else {
                self.block(src, e.to, depth + 1)?;
            }
            src.push_str("}\n");
        }
        src.push_str("}\n");
        Ok(())
    }
}

pub(super) fn render(graph: &Graph, hints: &[&str]) -> Result<String> {
    let locs = partition::<WIDTH>(hints, FIRST, |s, b| graph.rows[s].edges[b].to)?;
    let bank = graph.rows.iter().map(|r| r.count).max().unwrap();
    let mut src = String::new();
    let ids = table(graph, &locs, bank, &mut src)?;
    let base = src.len();
    writeln!(src, "let mut r=[0usize;{bank}];").unwrap();
    if locs[0].table {
        src.push_str("table(path,0,0,&mut r)");
        return Ok(src);
    }
    src.push_str("let mut state=0usize; let mut i=0usize;\nloop {match state {\n");
    let mut shared = vec![false; locs.len()];
    let mut seen = vec![false; locs.len()];
    shared[0] = true;
    for loc in locs.iter().filter(|l| !l.table) {
        let mut edges = (0..WIDTH).map(|b| edge(graph, loc, b)).collect::<Vec<_>>();
        edges.sort_unstable();
        edges.dedup();
        for e in edges {
            shared[e.to] |= seen[e.to];
            seen[e.to] = true;
        }
    }
    let mut native = Native {
        graph,
        locs: &locs,
        ids: &ids,
        shared,
        pending: BTreeSet::from([0]),
        base,
    };
    let mut emitted = BTreeSet::new();
    while let Some(i) = native.pending.pop_first() {
        if emitted.insert(i) {
            writeln!(src, "{i}=>{{").unwrap();
            native.block(&mut src, i, 0)?;
            src.push_str("}\n");
        }
    }
    src.push_str("_=>unreachable!(),}}");
    if src.len() - base > SOURCE_LIMIT {
        return Err(Error::NativeTooLarge {
            states: locs.iter().filter(|l| !l.table).count(),
            limit: SOURCE_LIMIT,
        });
    }
    Ok(src)
}
