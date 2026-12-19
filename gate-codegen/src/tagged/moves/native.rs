//! Stream tagged dispatch fragments directly into the host selector.
use super::{
    graph::Finish,
    render::{finish, Writer},
};

pub enum TaggedFragment<'a> {
    Bank(usize),
    Direct(usize),
    Start,
    Label(usize),
    Return(&'a Finish),
    Test(bool, &'a Finish),
    Default,
    Arm,
    Again,
    Delegate(usize),
    Jump(usize),
    Close,
    End,
}

pub fn write(out: &mut impl Writer, fragment: TaggedFragment<'_>) {
    use TaggedFragment::*;
    match fragment {
        Bank(n) => {
            out.text("let mut r=[0usize;");
            out.decimal(n);
            out.text("];\n");
        }
        Direct(addr) => {
            out.text("table(path,0,");
            out.decimal(addr);
            out.text(",&mut r)");
        }
        Start => {
            out.text("let mut state=0usize; let mut i=0usize;\n'_dispatch: loop {match state {\n")
        }
        Label(id) => {
            out.decimal(id);
            out.text("=>{\n");
        }
        Return(r) => {
            out.text("return ");
            finish(out, r.winner, &r.values);
            out.text(";\n");
        }
        Test(loops, r) => {
            if loops {
                out.text("loop {\n");
            }
            out.text("let Some(&b)=path.get(i) else {return ");
            finish(out, r.winner, &r.values);
            out.text("}; i+=1; match b {\n");
        }
        Default => out.text("_=>{\n"),
        Arm => out.text("=>{\n"),
        Again => out.text("continue;\n"),
        Delegate(addr) => {
            out.text("return table(path,i,");
            out.decimal(addr);
            out.text(",&mut r);\n");
        }
        Jump(id) => {
            out.text("state=");
            out.decimal(id);
            out.text("; continue '_dispatch;\n");
        }
        Close => out.text("}\n"),
        End => out.text("_=>unreachable!(),}}"),
    }
}
