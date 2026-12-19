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
