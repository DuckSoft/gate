//! Both backends consume the same verified plan. All transitions use safe Rust.
use super::{plan::Plan, state, Error, Result};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// Generated Rust for the native part of one host's selector.
pub(super) const SOURCE_LIMIT: usize = 4 * 1024 * 1024;

fn native_states(plan: &Plan) -> usize {
    plan.table.iter().filter(|&&t| !t).count()
}

fn too_large(plan: &Plan) -> Error {
    Error::NativeTooLarge {
        states: native_states(plan),
        limit: SOURCE_LIMIT,
    }
}

fn answer(plan: &Plan, i: usize) -> String {
    match plan.states[i].winner {
        None => "None".to_string(),
        Some(id) => format!("Some(RouteId({id}))"),
    }
}

struct Native<'a> {
    plan: &'a Plan,
    offsets: Vec<usize>,
    shared: Vec<bool>,
    pending: BTreeSet<usize>,
    // Where the native code starts in the output. The table comes first.
    base: usize,
}

impl Native<'_> {
    // A transition to a shared state rejoins the dispatcher. Inline only
    // single-predecessor chains, with bounded nesting for rustc.
    fn transition(&mut self, src: &mut String, target: usize, depth: usize) -> Result<()> {
        if self.plan.table[target] {
            writeln!(
                src,
                "return table(bytes.as_slice(), {});",
                self.offsets[target]
            )
            .unwrap();
        } else if state::terminal(&self.plan.states[target], target) {
            writeln!(src, "return {};", answer(self.plan, target)).unwrap();
        } else if self.shared[target] || depth >= 12 {
            self.pending.insert(target);
            writeln!(src, "state = {target}; continue;").unwrap();
        } else {
            self.block(src, target, depth + 1)?;
        }
        Ok(())
    }
    fn block(&mut self, src: &mut String, i: usize, depth: usize) -> Result<()> {
        if src.len() - self.base > SOURCE_LIMIT {
            return Err(too_large(self.plan));
        }
        writeln!(
            src,
            "let Some(&byte) = bytes.next() else {{ return {}; }}; match byte {{",
            answer(self.plan, i)
        )
        .unwrap();
        let mut groups = BTreeMap::<usize, Vec<usize>>::new();
        for (b, &to) in self.plan.states[i].next.iter().enumerate() {
            groups.entry(to).or_default().push(b);
        }
        let default = *groups.iter().max_by_key(|(_, v)| v.len()).unwrap().0;
        groups.remove(&default);
        for (dest, keys) in groups {
            crate::selectors::ranges::lower(src, &keys);
            src.push_str(" => {\n");
            self.transition(src, dest, depth)?;
            src.push_str("}\n");
        }
        src.push_str("_ => {\n");
        self.transition(src, default, depth)?;
        src.push_str("}\n}\n");
        Ok(())
    }
}

pub(super) fn render(plan: &Plan) -> Result<String> {
    let mut src = String::new();
    let mut columns = BTreeMap::new();
    let Some(offsets) = state::table(&plan.states, &plan.table, &mut src, move |key, next| {
        *columns.entry(key).or_insert(next)
    })
    .map_err(|e| Error::TableTooLarge {
        states: e.states,
        classes: e.classes,
        limit: state::TABLE_CELL_LIMIT,
    })?
    else {
        return Ok(src);
    };
    let base = src.len();
    let mut shared = vec![false; plan.states.len()];
    let mut seen = vec![false; plan.states.len()];
    shared[0] = true;
    for (i, s) in plan.states.iter().enumerate() {
        for &t in s.next.iter().collect::<BTreeSet<_>>() {
            shared[t] |= i == t || seen[t];
            seen[t] = true;
        }
    }
    let mut native = Native {
        plan,
        offsets,
        shared,
        pending: BTreeSet::from([0]),
        base,
    };
    let mut emitted = BTreeSet::new();
    src.push_str("let mut bytes = path.iter(); let mut state = 0usize;\nloop { match state {\n");
    while let Some(i) = native.pending.pop_first() {
        if !emitted.insert(i) {
            continue;
        }
        writeln!(src, "{i} => {{").unwrap();
        native.block(&mut src, i, 0)?;
        src.push_str("}\n");
    }
    src.push_str("_ => unreachable!(),\n} }\n");
    if src.len() - base > SOURCE_LIMIT {
        return Err(too_large(plan));
    }
    Ok(src)
}
