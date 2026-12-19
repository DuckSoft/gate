//! Stream the selector functions and their dispatch entries together.
//! The two buffers share the host index. Returned byte offsets cover
//! exactly the body read back by the optional TDFA exporter.
use std::fmt::Write;
pub(crate) mod native;
pub(crate) mod ranges;

pub trait Writer {
    fn text(&mut self, s: &str);
    fn decimal(&mut self, index: usize);
    fn position(&self) -> usize;
}

impl Writer for String {
    fn text(&mut self, s: &str) {
        self.push_str(s);
    }

    fn decimal(&mut self, index: usize) {
        write!(self, "{index}").unwrap();
    }

    fn position(&self) -> usize {
        self.len()
    }
}

pub fn append<W: Writer>(
    source: &mut W,
    table: &mut W,
    index: usize,
    tagged: bool,
    body: &str,
    plans: &str,
) -> (usize, usize) {
    source.text("#[allow(unused_mut, unused_variables, unused_assignments, clippy::never_loop, clippy::question_mark)]\nfn host_");
    source.decimal(index);
    source.text("(path: &[u8]) -> Option<(RouteId,Spans)> {\n");
    let start = source.position();
    if tagged {
        source.text(body);
    } else {
        source.text("fn plain(path:&[u8])->Option<RouteId>{ ");
        source.text(body);
        source.text(" }\nplain(path).map(|id| (id,Spans::new(&[])))");
    }
    let end = source.position();
    source.text("}\n");
    if index != 0 {
        table.text(", ");
    }
    table.text("Selector { run:host_");
    table.decimal(index);
    table.text(", plans:&[");
    table.text(plans);
    table.text("] }");
    (start, end)
}

pub fn finish<W: Writer>(source: &mut W, table: &str) {
    source.text("static SELECTORS: [Selector; SITE.hosts.len()] = [");
    source.text(table);
    source.text("];\n");
}

/// Spell array literals explicitly so generated Rust does not depend on
/// the standard library's Debug representation of slices.
pub(crate) fn array<T: Copy + Into<usize>>(out: &mut impl Writer, values: &[T]) {
    out.text("[");
    let mut i = 0;
    while i < values.len() {
        if i != 0 {
            out.text(", ");
        }
        out.decimal(values[i].into());
        i += 1;
    }
    out.text("]");
}

/// The top bit marks a terminal and is never a valid row offset.
pub(crate) fn table_tag(count: usize) -> usize {
    if count <= 32768 {
        32768
    } else {
        2147483648
    }
}

pub(crate) fn plain_table(
    out: &mut impl Writer,
    class: &[u8],
    cells: &[usize],
    width: usize,
    tag: usize,
) {
    out.text(
        "fn table(path: &[u8], mut row: usize) -> Option<RouteId> {
        static CLASS: [u8; 256] = ",
    );
    array(out, class);
    out.text(
        ";
        static DATA: [",
    );
    out.text(if tag == 32768 { "u16" } else { "u32" });
    out.text("; ");
    out.decimal(cells.len());
    out.text("] = ");
    array(out, cells);
    out.text(
        ";
        for &byte in path {
            row = DATA[row + CLASS[byte as usize] as usize] as usize;
            if row >= ",
    );
    out.decimal(tag);
    out.text(
        " {
                return ((row - ",
    );
    out.decimal(tag);
    out.text(
        ") as u32).checked_sub(1).map(RouteId);
            }
        }
        (DATA[row + ",
    );
    out.decimal(width);
    out.text(
        "] as u32).checked_sub(1).map(RouteId)
    }
",
    );
}

/// Keep numbering, dispatch and optional dump ranges in host order.
/// Only one compiled host body needs to be retained at a time.
pub fn stream<H, W: Writer>(
    hosts: &[H],
    source: &mut W,
    table: &mut W,
    compile: impl Fn(usize, &H) -> (bool, String, String),
    mut record: impl FnMut(bool, usize, usize),
) {
    let mut i = 0;
    while i < hosts.len() {
        let (tagged, body, plans) = compile(i, &hosts[i]);
        let (start, end) = append(source, table, i, tagged, body.as_str(), plans.as_str());
        record(tagged, start, end);
        i += 1;
    }
}
