//! Rust syntax for a tagged table. The byte literal, byte classes and
//! match arms are streamed separately by the table builder.
use super::{
    graph::Finish,
    render::{finish, Writer},
};

pub fn cell(out: &mut impl Writer, size: usize, mask: usize, shift: u32) {
    out.text("#[inline]\nfn cell(index:usize)->(usize,usize) {\n    let mut bytes = [0u8; 8];\n    bytes[..");
    out.decimal(size);
    out.text("].copy_from_slice(&DATA.as_chunks::<");
    out.decimal(size);
    out.text(">().0[index]);\n    let value = u64::from_le_bytes(bytes);\n    ((value & ");
    out.decimal(mask);
    out.text(") as usize,(value >> ");
    out.decimal(shift as usize);
    out.text(") as usize)\n}\n");
}

pub fn result(out: &mut impl Writer, index: usize, r: &Finish) {
    out.decimal(index);
    out.text("=>");
    finish(out, r.winner, &r.values);
    out.text(",\n");
}

pub fn dispatch(
    out: &mut impl Writer,
    bank: usize,
    count: usize,
    width: usize,
    moves: &str,
    results: &str,
) {
    out.text(";\nfn table(path: &[u8], mut i: usize, mut state: usize, r: &mut [usize; ");
    out.decimal(bank);
    out.text("]) -> Option<(RouteId, Spans)> {\n    while state < ");
    out.decimal(count);
    out.text(" {\n        let Some(&b) = path.get(i) else {\n            state = cell(state + ");
    out.decimal(width);
    out.text(").0;\n            break;\n        };\n        let (next, op) = cell(state + CLASS[b as usize] as usize);\n        i += 1;\n        match op {\n            0 => {},\n            ");
    out.text(moves);
    out.text("\n            _ => unreachable!(),\n        }\n        state = next;\n    }\n    match state - ");
    out.decimal(count);
    out.text(" {\n        ");
    out.text(results);
    out.text("\n        _ => unreachable!(),\n    }\n}\n");
}
