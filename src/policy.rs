// The generated predicate is generic over two read-only operations. The
// serving binary specializes it to borrowed session data at compile time.
include!(concat!(env!("OUT_DIR"), "/policies.rs"));

struct Snapshot<'a> {
    subject: &'a str,
    slots: &'a [Vec<String>],
}

impl Claims for Snapshot<'_> {
    fn subject(&self, value: &str) -> bool {
        self.subject == value
    }

    fn contains(&self, slot: usize, value: &str) -> bool {
        self.slots
            .get(slot)
            .is_some_and(|xs| xs.iter().any(|x| x == value))
    }
}

pub fn allow(id: usize, provider: usize, subject: &str, slots: &[Vec<String>]) -> bool {
    decide(id, provider, &Snapshot { subject, slots })
}
