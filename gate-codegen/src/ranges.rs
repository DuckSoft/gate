//! Group consecutive byte keys into inclusive Rust match patterns.
pub fn lower(keys: &[usize], emit: &mut impl FnMut(usize, usize)) {
    if keys.is_empty() {
        return;
    }
    let mut start = keys[0];
    let mut end = start;
    let mut i = 1;
    while i < keys.len() {
        let b = keys[i];
        if b != end + 1 {
            emit(start, end);
            start = b;
        }
        end = b;
        i += 1;
    }
    emit(start, end);
}
