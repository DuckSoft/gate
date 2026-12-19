//! Bit fields shared by table construction and its readback check.
pub(crate) fn pack(low: usize, high: usize, shift: u32) -> u64 {
    (low as u64) | ((high as u64) << shift)
}

pub(crate) fn unpack(value: u64, shift: u32) -> (usize, usize) {
    (
        (value & ((1 << shift) - 1)) as usize,
        (value >> shift) as usize,
    )
}

/// Read a completed row back through its byte classes. The last column
/// is reserved for EOF, which must finish without a transfer.
pub(crate) fn verify(
    base: usize,
    width: usize,
    classes: &[u8],
    finish: usize,
    read: impl Fn(usize) -> (usize, usize),
    expected: impl Fn(usize) -> (usize, usize),
) {
    let (end, op) = read(base + width);
    assert!(end == finish && op == 0);
    let mut b = 0;
    while b < classes.len() {
        let col = classes[b] as usize;
        assert!(col < width);
        let (to, op) = read(base + col);
        let (target, command) = expected(b);
        assert!(to == target && op == command);
        b += 1;
    }
}
