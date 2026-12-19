//! Syntax shared by native branches and packed-table dispatch.
use super::Source;

pub trait Writer {
    fn text(&mut self, text: &str);
    fn decimal(&mut self, value: usize);
}

fn register(out: &mut impl Writer, slot: usize) {
    out.text("r[");
    out.decimal(slot);
    out.text("]");
}

fn operand(out: &mut impl Writer, value: Source, eof: bool) {
    match value {
        Source::Unset => out.text("0"),
        Source::Old(slot) => register(out, slot),
        Source::Boundary if eof => out.text("path.len()+1"),
        Source::Boundary => out.text("i"),
    }
}

pub fn assignment<W: Writer>(lhs: &mut W, rhs: &mut W, slot: usize, value: Source) {
    register(lhs, slot);
    lhs.text(",");
    operand(rhs, value, false);
    rhs.text(",");
}

pub fn finish(out: &mut impl Writer, winner: Option<u32>, values: &[Source]) {
    let Some(id) = winner else {
        out.text("None");
        return;
    };
    out.text("Some((RouteId(");
    out.decimal(id as usize);
    out.text("), Spans::new(&[");
    let mut j = 0;
    while j < values.len() {
        out.text("(");
        operand(out, values[j], true);
        j += 1;
        out.text(",");
        operand(out, values[j], true);
        j += 1;
        out.text("),");
    }
    out.text("])))");
}
