//! Pure slice/index bounds validators shared by daemon routing and capture
//! lookup, extracted directly through Aeneas (`Shared/BoundsProof.lean`).

/// Validate that every 1-based capture span `(a, b)` returned by a compiled
/// selector is either `(0, 0)` (nonparticipating optional capture) or a valid
/// byte range `[a - 1, b - 1)` within `0..=path_len`.
pub(crate) fn check_spans(path_len: usize, spans: &[(usize, usize)]) -> bool {
    let mut i = 0;
    while i < spans.len() {
        let (a, b) = spans[i];
        if a == 0 && b == 0 {
            // Nonparticipating optional capture.
        } else if a > 0 && a <= b && b - 1 <= path_len {
            // Participating byte interval [a - 1, b - 1) inside path.
        } else {
            return false;
        }
        i += 1;
    }
    true
}

/// Validate that a route ID returned by a compiled selector is in bounds for
/// the host's route table.
pub(crate) fn check_route_id(id: u32, route_count: usize) -> bool {
    (id as usize) < route_count
}

/// Validate that a template capture slot index is in bounds for the capture
/// span slice.
pub(crate) fn check_group_slot(slot: usize, span_count: usize) -> bool {
    slot < span_count
}
