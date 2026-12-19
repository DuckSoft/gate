"""Build candidate certificates. Only the Lean checker decides acceptance."""
from collections import deque
import json
from pathlib import Path
import sys

from decode import ALPHABET, BOUNDARY, UNSET, Decoder, require


def product(left, right):
    """Retain a predecessor for each distinct parallel transfer, not just
    each state pair. Two different bytes can demand different equations."""
    pairs = [(0, 0)]
    ids = {(0, 0): 0}
    predecessors = [set()]
    next_ids = []
    for i, (a, b) in enumerate(pairs):
        row = []
        for k in range(len(ALPHABET)):
            x, xs = left[a][3][k] if left[a][3] else (a, ())
            y, ys = right[b][3][k] if right[b][3] else (b, ())
            key = (x, y)
            if key not in ids:
                require(len(pairs) < 8192, "inconclusive TDFA check, more than 8192 state pairs")
                ids[key] = len(pairs)
                pairs.append(key)
                predecessors.append(set())
            j = ids[key]
            row.append(j)
            predecessors[j].add((i, tuple(xs), tuple(ys)))
        next_ids.append(row)
    return pairs, predecessors, next_ids


def propose(left, right):
    pairs, predecessors, next_ids = product(left, right)
    equations = [set() for _ in pairs]
    todo = deque()

    def demand(i, x, y):
        # A fresh operand can only agree with another fresh operand.
        # Leave inconsistent obligations for Lean to reject, including
        # differing winners and arities. There is no negative oracle here.
        if BOUNDARY in (x, y) or x == y == UNSET or (x, y) in equations[i]:
            return
        equations[i].add((x, y))
        todo.append((i, x, y))

    def pull(moves, slot):
        return slot if slot == UNSET or not moves else moves[slot]

    for i, (a, b) in enumerate(pairs):
        for x, y in zip(left[a][2], right[b][2]):
            demand(i, x, y)
    while todo:
        j, x, y = todo.popleft()
        for i, xs, ys in predecessors[j]:
            demand(i, pull(xs, x), pull(ys, y))
    return [[a, b, sorted(equations[i]), next_ids[i]] for i, (a, b) in enumerate(pairs)]


def write(path, groups, left, right, certificate=None):
    if certificate is None:
        certificate = propose(left, right)
    with path.open("w") as out:
        json.dump(["gate-tdfa", 1, groups, left, right, certificate], out, separators=(",", ":"))


def produce(root, out):
    for name in ("host", "moves", "quotient"):
        site = root / name
        groups, raw = json.loads((site / "raw.json").read_bytes())
        if name != "moves":
            counts, optimized = json.loads((site / "reduced.json").read_bytes())
            require(groups == counts, "inconsistent capture arities")
            write(out / f"{name}-reduced.json", groups, raw, optimized)
        for kind in ("native", "mixed", "table_only"):
            # Keep the original line endings. Unknown syntax must fail closed.
            body = (site / f"{kind}.rs").read_bytes().decode("ascii")
            machine = Decoder(body).decode()
            write(out / f"{name}-{kind}.json", groups, raw, machine)


if __name__ == "__main__":
    produce(Path(sys.argv[1]), Path(sys.argv[2]))
