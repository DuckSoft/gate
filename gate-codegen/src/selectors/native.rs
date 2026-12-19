//! Source fragments for the plain selector. Route answers are streamed
//! directly into the output, including in inlined states.
use super::{ranges, Writer};

pub(crate) enum Fragment<'a> {
    Start,
    Label(usize),
    Branch(Option<u32>),
    Arm(&'a [usize]),
    Default,
    Return(Option<u32>),
    Delegate(usize),
    Jump(usize),
    Close,
    EndBranch,
    Finish,
}

fn answer(out: &mut impl Writer, route: Option<u32>) {
    if let Some(id) = route {
        out.text("Some(RouteId(");
        out.decimal(id as usize);
        out.text("))");
    } else {
        out.text("None");
    }
}

pub(crate) fn write(out: &mut impl Writer, fragment: Fragment<'_>) {
    use Fragment::*;
    match fragment {
        Start => {
            out.text("let mut bytes = path.iter(); let mut state = 0usize;\nloop { match state {\n")
        }
        Label(id) => {
            out.decimal(id);
            out.text(" => {\n");
        }
        Branch(route) => {
            out.text("let Some(&byte) = bytes.next() else { return ");
            answer(out, route);
            out.text("; }; match byte {\n");
        }
        Arm(keys) => {
            ranges::lower(out, keys);
            out.text(" => {\n");
        }
        Default => out.text("_ => {\n"),
        Return(route) => {
            out.text("return ");
            answer(out, route);
            out.text(";\n");
        }
        Delegate(offset) => {
            out.text("return table(bytes.as_slice(), ");
            out.decimal(offset);
            out.text(");\n");
        }
        Jump(id) => {
            out.text("state = ");
            out.decimal(id);
            out.text("; continue;\n");
        }
        Close => out.text("}\n"),
        EndBranch => out.text("}\n}\n"),
        Finish => out.text("_ => unreachable!(),\n} }\n"),
    }
}

/// A transfer either finishes the request, schedules a dispatcher label
/// or continues with a nested block. Only the caller owns the worklist.
pub(crate) enum Continuation {
    Done,
    Schedule,
    Inline,
}

pub(crate) fn transition(
    out: &mut impl Writer,
    states: &[crate::state::State],
    table: &[bool],
    offsets: &[usize],
    shared: &[bool],
    target: usize,
    depth: usize,
) -> Continuation {
    if table[target] {
        write(out, Fragment::Delegate(offsets[target]));
    } else if crate::state::terminal(&states[target], target) {
        write(out, Fragment::Return(states[target].winner));
    } else if shared[target] || depth >= 12 {
        write(out, Fragment::Jump(target));
        return Continuation::Schedule;
    } else {
        return Continuation::Inline;
    }
    Continuation::Done
}

/// Match arms group input bytes by target. Each group's keys are in
/// increasing order so the range writer can merge consecutive bytes.
pub(crate) fn groups(row: &crate::state::State) -> std::collections::BTreeMap<usize, Vec<usize>> {
    let mut groups = std::collections::BTreeMap::<usize, Vec<usize>>::new();
    let mut b = 0;
    while b < crate::state::ALPHABET {
        groups.entry(row.next[b]).or_default().push(b);
        b += 1;
    }
    groups
}
