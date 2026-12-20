#[derive(Clone, Copy)]
pub enum Edge {
    Always,
    Start,
    End,
    Bytes(u128),
}

fn enqueue(seen: &mut [u32], epoch: u32, queue: &mut Vec<usize>, node: usize) {
    if seen[node] != epoch {
        seen[node] = epoch;
        queue.push(node);
    }
}

fn expand(
    row: &[(Edge, usize)],
    start: bool,
    end: bool,
    seen: &mut [u32],
    epoch: u32,
    queue: &mut Vec<usize>,
) {
    let mut j = 0;
    while j < row.len() {
        let (edge, to) = row[j];
        let enabled = match edge {
            Edge::Always => true,
            Edge::Start => start,
            Edge::End => end,
            Edge::Bytes(_) => false,
        };
        if enabled {
            enqueue(seen, epoch, queue, to);
        }
        j += 1;
    }
}

/// The result doubles as a FIFO. Mark before enqueueing, so even
/// epsilon cycles add each node to the queue at most once.
pub fn closure(
    edges: &[Vec<(Edge, usize)>],
    seen: &mut [u32],
    epoch: u32,
    seeds: &[usize],
    start: bool,
    end: bool,
) -> Vec<usize> {
    let mut queue = Vec::new();
    let mut j = 0;
    while j < seeds.len() {
        enqueue(seen, epoch, &mut queue, seeds[j]);
        j += 1;
    }
    let mut i = 0;
    while i < queue.len() {
        let node = queue[i];
        expand(&edges[node], start, end, seen, epoch, &mut queue);
        i += 1;
    }
    queue
}

fn consume(row: &[(Edge, usize)], bit: u128, dst: &mut Vec<usize>) {
    let mut j = 0;
    while j < row.len() {
        let (edge, to) = row[j];
        if let Edge::Bytes(mask) = edge {
            if accepts_byte(mask, bit) {
                dst.push(to);
            }
        }
        j += 1;
    }
}

/// Collect destinations before taking epsilon closure. Different edges
/// can reach the same destination, so closure also deduplicates the seeds.
pub fn targets(edges: &[Vec<(Edge, usize)>], active: &[usize], bit: u128) -> Vec<usize> {
    let mut dst = Vec::new();
    let mut i = 0;
    while i < active.len() {
        consume(&edges[active[i]], bit, &mut dst);
        i += 1;
    }
    dst
}

/// A component of the byte-class key. Equal keys allow sharing a transition.
pub fn accepts_byte(mask: u128, bit: u128) -> bool {
    mask & bit != 0
}

/// Visit marks are reused across all closures for the same graph.
/// Start again at one after erasing the preceding epoch cycle.
pub fn next_epoch(seen: &mut [u32], epoch: u32) -> u32 {
    if epoch == u32::MAX {
        seen.fill(0);
        1
    } else {
        epoch + 1
    }
}

pub fn bit(b: u8) -> u128 {
    if b >= 128 {
        0
    } else {
        1u128 << b
    }
}

/// Finish an anchored trie path. A prefix ending in a slash already
/// includes the segment boundary. Other prefixes must test for it.
pub fn literal_edges(prefix: bool, trailing_slash: bool) -> (Edge, Option<Edge>) {
    match (prefix, trailing_slash) {
        (false, _) => (Edge::End, None),
        (true, true) => (Edge::Always, None),
        (true, false) => (Edge::End, Some(Edge::Bytes(bit(b'/')))),
    }
}

/// Restrict a byte or Unicode class to the route DFA's ASCII alphabet.
pub fn class_mask(contains: impl Fn(u8) -> bool) -> u128 {
    let mut mask = 0;
    let mut b = 0;
    while b < 128 {
        if contains(b) {
            mask |= bit(b);
        }
        b += 1;
    }
    mask
}

/// Keep the owner and adjacency arrays indexed by the same node ID.
pub fn new_node<T>(edges: &mut Vec<Vec<(Edge, usize)>>, owners: &mut Vec<T>, owner: T) -> usize {
    let id = edges.len();
    edges.push(Vec::new());
    owners.push(owner);
    id
}

pub fn insert(edges: &mut [Vec<(Edge, usize)>], from: usize, edge: Edge, to: usize) {
    edges[from].push((edge, to));
}

/// Evaluate each byte class once. Its first byte supplies all later
/// destinations, including the case where the destination is state zero.
pub fn transitions<const N: usize, E>(
    repr: &[usize],
    mut direct: impl FnMut(usize) -> Result<usize, E>,
) -> Result<[usize; N], E> {
    let mut next = [0; N];
    let mut b = 0;
    while b < N {
        let r = repr[b];
        next[b] = if r < b { next[r] } else { direct(b)? };
        b += 1;
    }
    Ok(next)
}

fn has_full_loop(row: &[(Edge, usize)], node: usize) -> bool {
    let mut j = 0;
    while j < row.len() {
        let (edge, to) = row[j];
        if to == node {
            if let Edge::Bytes(mask) = edge {
                if mask == u128::MAX {
                    return true;
                }
            }
        }
        j += 1;
    }
    false
}

fn check_role_edge(
    from: usize,
    edge: Edge,
    to: usize,
    node_count: usize,
    is_unowned: &impl Fn(usize) -> bool,
    same_owner: &impl Fn(usize, usize) -> bool,
    is_exclusion: &impl Fn(usize) -> bool,
) -> bool {
    if to >= node_count {
        return false;
    }
    if !is_unowned(from) && !same_owner(from, to) {
        return false;
    }
    if is_exclusion(to) {
        match edge {
            Edge::Start => from == 0,
            Edge::Always | Edge::Bytes(_) => same_owner(from, to) && is_exclusion(from),
            Edge::End => false,
        }
    } else {
        true
    }
}

fn check_role_row(
    from: usize,
    row: &[(Edge, usize)],
    node_count: usize,
    is_unowned: &impl Fn(usize) -> bool,
    same_owner: &impl Fn(usize, usize) -> bool,
    is_exclusion: &impl Fn(usize) -> bool,
) -> bool {
    let mut j = 0;
    while j < row.len() {
        let (edge, to) = row[j];
        if !check_role_edge(
            from,
            edge,
            to,
            node_count,
            is_unowned,
            same_owner,
            is_exclusion,
        ) {
            return false;
        }
        j += 1;
    }
    true
}

fn check_roles_rows(
    edges: &[Vec<(Edge, usize)>],
    is_unowned: &impl Fn(usize) -> bool,
    same_owner: &impl Fn(usize, usize) -> bool,
    is_exclusion: &impl Fn(usize) -> bool,
    is_terminal: &impl Fn(usize) -> bool,
) -> bool {
    let mut u = 0;
    while u < edges.len() {
        if is_terminal(u) && !has_full_loop(&edges[u], u) {
            return false;
        }
        if !check_role_row(
            u,
            &edges[u],
            edges.len(),
            is_unowned,
            same_owner,
            is_exclusion,
        ) {
            return false;
        }
        u += 1;
    }
    true
}

/// Validate NFA ownership isolation, anchored exclusion entry guards, and
/// sticky full-byte loops on accept/marker terminals before determinization.
pub fn check_roles(
    edges: &[Vec<(Edge, usize)>],
    is_unowned: impl Fn(usize) -> bool,
    same_owner: impl Fn(usize, usize) -> bool,
    is_exclusion: impl Fn(usize) -> bool,
    is_terminal: impl Fn(usize) -> bool,
) -> bool {
    if edges.is_empty() {
        return false;
    }
    check_roles_rows(edges, &is_unowned, &same_owner, &is_exclusion, &is_terminal)
}

fn check_mask_classes(mask: u128, repr: &[usize]) -> bool {
    let mut b = 0;
    while b < 128 {
        let r = repr[b];
        if accepts_byte(mask, bit(b as u8)) != accepts_byte(mask, bit(r as u8)) {
            return false;
        }
        b += 1;
    }
    true
}

fn check_row_classes(row: &[(Edge, usize)], repr: &[usize]) -> bool {
    let mut j = 0;
    while j < row.len() {
        let (edge, _) = row[j];
        if let Edge::Bytes(mask) = edge {
            if !check_mask_classes(mask, repr) {
                return false;
            }
        }
        j += 1;
    }
    true
}

fn check_repr_fixed(repr: &[usize]) -> bool {
    let mut b = 0;
    while b < 128 {
        let r = repr[b];
        if r > b || repr[r] != r {
            return false;
        }
        b += 1;
    }
    true
}

fn check_edges_classes(edges: &[Vec<(Edge, usize)>], repr: &[usize]) -> bool {
    let mut u = 0;
    while u < edges.len() {
        if !check_row_classes(&edges[u], repr) {
            return false;
        }
        u += 1;
    }
    true
}

/// Validate that `repr` maps every ASCII byte `b < 128` to an earlier or equal
/// fixed-point representative with identical acceptance on every byte edge.
pub fn check_classes(edges: &[Vec<(Edge, usize)>], repr: &[usize]) -> bool {
    if repr.len() != 128 {
        return false;
    }
    if !check_repr_fixed(repr) {
        return false;
    }
    check_edges_classes(edges, repr)
}
