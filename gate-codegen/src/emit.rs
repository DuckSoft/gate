//! Both backends consume the same verified plan. All transitions use safe Rust.
use super::{plan::Plan, state, Error, Result};
use crate::selectors::native::{groups, transition, write, Continuation, Fragment};
use std::collections::{BTreeMap, BTreeSet};

/// Generated Rust for the native part of one host's selector.
pub(super) const SOURCE_LIMIT: usize = 4 * 1024 * 1024;

fn native_states(plan: &Plan) -> usize {
    plan.table().iter().filter(|&&t| !t).count()
}

fn too_large(plan: &Plan) -> Error {
    Error::NativeTooLarge {
        states: native_states(plan),
        limit: SOURCE_LIMIT,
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
        match transition(
            src,
            self.plan.states(),
            self.plan.table(),
            &self.offsets,
            &self.shared,
            target,
            depth,
        ) {
            Continuation::Done => {}
            Continuation::Schedule => {
                self.pending.insert(target);
            }
            Continuation::Inline => self.block(src, target, depth + 1)?,
        }
        Ok(())
    }
    fn block(&mut self, src: &mut String, i: usize, depth: usize) -> Result<()> {
        if src.len() - self.base > SOURCE_LIMIT {
            return Err(too_large(self.plan));
        }
        write(src, Fragment::Branch(self.plan.states()[i].winner));
        let mut groups = groups(&self.plan.states()[i]);
        let default = *groups.iter().max_by_key(|(_, v)| v.len()).unwrap().0;
        groups.remove(&default);
        let arms: Vec<_> = groups.into_iter().collect();
        if !crate::selectors::ranges::check_groups(
            0,
            crate::ALPHABET,
            arms.len(),
            |a| &arms[a].1,
            |a, k| arms[a].0 == self.plan.states()[i].next[k],
            |k| default == self.plan.states()[i].next[k],
        ) {
            return Err(Error::Invalid {
                rule: None,
                message: "invalid plain native byte groups".into(),
            });
        }
        for (dest, keys) in arms {
            write(src, Fragment::Arm(&keys));
            self.transition(src, dest, depth)?;
            write(src, Fragment::Close);
        }
        write(src, Fragment::Default);
        self.transition(src, default, depth)?;
        write(src, Fragment::EndBranch);
        Ok(())
    }
}

pub(super) fn render(plan: &Plan) -> Result<String> {
    let mut src = String::new();
    let mut columns = BTreeMap::new();
    let Some(offsets) = state::table(plan.states(), plan.table(), &mut src, move |key, next| {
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
    let mut shared = vec![false; plan.states().len()];
    let mut seen = vec![false; plan.states().len()];
    shared[0] = true;
    for (i, s) in plan.states().iter().enumerate() {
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
    write(&mut src, Fragment::Start);
    while let Some(i) = native.pending.pop_first() {
        if !emitted.insert(i) {
            continue;
        }
        write(&mut src, Fragment::Label(i));
        native.block(&mut src, i, 0)?;
        write(&mut src, Fragment::Close);
    }
    write(&mut src, Fragment::Finish);
    if src.len() - base > SOURCE_LIMIT {
        return Err(too_large(plan));
    }
    Ok(src)
}
