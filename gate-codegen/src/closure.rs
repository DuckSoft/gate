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
