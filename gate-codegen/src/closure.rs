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
