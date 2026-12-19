//! Stream the selector functions and their dispatch entries together.
//! The two buffers share the host index. Returned byte offsets cover
//! exactly the body read back by the optional TDFA exporter.
use std::fmt::Write;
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
