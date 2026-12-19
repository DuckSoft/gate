//! Shared Rust string literal escaping for policies and capture plans.
use std::fmt::Write;

pub(crate) trait Writer<'a> {
    type Chars;
    fn same(a: &str, b: &str) -> bool;
    fn code(ch: char) -> u32;
    fn chars(value: &'a str) -> Self::Chars;
    fn next(iter: &mut Self::Chars) -> Option<char>;
    fn text(&mut self, value: &str);
    fn decimal(&mut self, index: usize);
    fn character(&mut self, c: char);
    fn unicode(&mut self, c: char);
}

pub(crate) fn literal<'a, W: Writer<'a>>(out: &mut W, value: &'a str) {
    out.character('"');
    let mut chars = W::chars(value);
    while let Some(ch) = W::next(&mut chars) {
        if W::code(ch) == 34 || W::code(ch) == 92 {
            out.text("\\");
            out.character(ch);
        } else if 32 <= W::code(ch) && W::code(ch) <= 126 {
            out.character(ch);
        } else {
            out.unicode(ch);
        }
    }
    out.character('"');
}

impl<'a> Writer<'a> for String {
    type Chars = std::str::Chars<'a>;

    fn same(a: &str, b: &str) -> bool {
        a == b
    }
    fn code(ch: char) -> u32 {
        ch as u32
    }
    fn chars(value: &'a str) -> Self::Chars {
        value.chars()
    }
    fn next(iter: &mut Self::Chars) -> Option<char> {
        iter.next()
    }
    fn text(&mut self, value: &str) {
        self.push_str(value);
    }
    fn decimal(&mut self, index: usize) {
        write!(self, "{index}").unwrap();
    }
    fn character(&mut self, ch: char) {
        self.push(ch);
    }
    fn unicode(&mut self, ch: char) {
        self.extend(ch.escape_unicode());
    }
}
