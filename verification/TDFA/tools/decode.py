"""Decode only Gate's tagged selector bodies. Reject unfamiliar syntax.

The decoder is part of the trust boundary. It reads the source sent to
rustc, including default arms, inlined decisions and the packed table.
It receives no Rust graph, state correspondence or optimizer metadata.
"""
import codecs
import re

ALPHABET = range(33, 127)
UNSET, BOUNDARY = -1, -2


def require(condition, message):
    if not condition:
        raise ValueError(message)


class Decoder:
    def __init__(self, rust):
        self.text = rust
        self.pos = 0
        self.rows = {}
        self.bank = None

    def take(self, literal):
        if self.text.startswith(literal, self.pos):
            self.pos += len(literal)
            return True
        return False

    def expect(self, literal):
        require(self.take(literal), f"expected {literal!r} at {self.pos}")

    def parse(self, pattern):
        match = re.compile(pattern).match(self.text, self.pos)
        require(match, f"expected {pattern!r} at {self.pos}")
        self.pos = match.end()
        return match[0]

    def number(self):
        return int(self.parse(r"0|[1-9][0-9]*"))

    def slot(self):
        self.expect("r[")
        i = self.number()
        self.expect("]")
        require(i < self.bank, "slot outside bank")
        return i

    def source(self, boundary):
        if self.take(boundary):
            return BOUNDARY
        if self.take("0"):
            return UNSET
        return self.slot()

    def moves(self):
        # All RHS operands refer to the original bank, including swaps.
        op = list(range(self.bank))
        if self.take("("):
            dest = []
            while not self.take(")=("):
                dest.append(self.slot())
                self.expect(",")
            require(dest and len(set(dest)) == len(dest), "bad assignment targets")
            for i in dest:
                op[i] = self.source("i")
                self.expect(",")
            self.expect(");\n")
        return op

    def answer(self):
        if self.take("None"):
            return UNSET, []
        self.expect("Some((RouteId(")
        route = self.number()
        self.expect("), Spans::new(&[")
        endpoints = []
        while self.take("("):
            endpoints.append(self.source("path.len()+1"))
            self.expect(",")
            endpoints.append(self.source("path.len()+1"))
            self.expect("),")
        self.expect("])))")
        return route, endpoints

    def add(self, key, answer, edges):
        require(key not in self.rows, f"duplicate row {key}")
        self.rows[key] = (*answer, edges)

    def target(self, key, looping):
        if self.take("continue;\n"):
            require(looping, "continue outside local loop")
            return key
        if self.take("state="):
            state = self.number()
            self.expect("; continue '_dispatch;\n")
            return "state", state
        if self.take("return table(path,i,"):
            address = self.number()
            self.expect(",&mut r);\n")
            return "table", address
        target = ("inline", self.pos)
        self.block(target)
        return target

    def keys(self):
        keys = set()
        while True:
            first = self.number()
            last = self.number() if self.take("..=") else first
            require(33 <= first <= last <= 126, "bad byte range")
            keys.update(range(first, last + 1))
            if not self.take("|"):
                return keys

    def block(self, key):
        if self.take("return "):
            self.add(key, self.answer(), [])
            self.expect(";\n")
            return
        looping = self.take("loop {\n")
        self.expect("let Some(&b)=path.get(i) else {return ")
        answer = self.answer()
        self.expect("}; i+=1; match b {\n")
        edges = {}
        while True:
            default = self.take("_")
            keys = set(ALPHABET).difference(edges) if default else self.keys()
            require(not keys.intersection(edges), "overlapping branches")
            self.expect("=>{\n")
            op = self.moves()
            dest = self.target(key, looping)
            self.expect("}\n")
            edges.update(dict.fromkeys(keys, (dest, op)))
            if default:
                break
        self.expect("}\n")
        if looping:
            self.expect("}\n")
        self.add(key, answer, [edges[b] for b in ALPHABET])

    def table(self):
        # Admit only the byte escapes emitted by std::ascii::escape_default.
        self.expect('static DATA:&[u8]=b"')
        escaped = self.parse(r"""(?:[ !#-\[\]-~]|\\(?:x[0-9a-f]{2}|[\\'"nrt]))*""")
        data = codecs.escape_decode(escaped.encode("ascii"))[0]
        self.expect('";\n#[inline]\nfn cell(index:usize)->(usize,usize) {\n'
                    '    let mut bytes = [0u8; 8];\n    bytes[..')
        size = self.number()
        require(size in (1, 2, 4, 8), "bad cell width")
        self.expect(f"].copy_from_slice(&DATA.as_chunks::<{size}>().0[index]);\n"
                    "    let value = u64::from_le_bytes(bytes);\n    ((value & ")
        mask = self.number()
        self.expect(") as usize,(value >> ")
        shift = self.number()
        require(shift < size * 8 and mask == (1 << shift) - 1, "bad cell packing")
        self.expect(") as usize)\n}\nstatic CLASS: [u8; 128] = [")
        classes = [int(x) for x in self.parse(r"[0-9]+(?:, [0-9]+){127}").split(", ")]
        self.expect("];\nfn table(path: &[u8], mut i: usize, mut state: usize, r: &mut [usize; ")
        self.bank = self.number()
        require(self.bank <= 256, "oversized bank")
        self.expect("]) -> Option<(RouteId, Spans)> {\n    while state < ")
        count = self.number()
        self.expect(" {\n        let Some(&b) = path.get(i) else {\n            state = cell(state + ")
        width = self.number()
        require(width > max(classes) and count % (width + 1) == 0 and
                len(data) == count * size, "bad table dimensions")
        self.expect(""").0;
            break;
        };
        let (next, op) = cell(state + CLASS[b as usize] as usize);
        i += 1;
        match op {
            0 => {},
            """)
        programs = {0: list(range(self.bank))}
        while not self.take("\n            _ => unreachable!(),\n"):
            op = self.number()
            require(op not in programs, "duplicate transfer")
            self.expect("=>{\n")
            programs[op] = self.moves()
            self.expect("}\n")
        self.expect("        }\n        state = next;\n    }\n    match state - ")
        require(self.number() == count, "bad finish address base")
        self.expect(" {\n        ")
        while not self.take("\n        _ => unreachable!(),\n    }\n}\n"):
            address = count + self.number()
            self.expect("=>")
            self.add(("table", address), self.answer(), [])
            self.expect(",\n")

        def cell(i):
            x = int.from_bytes(data[i * size:(i + 1) * size], "little")
            return ("table", x & mask), programs[x >> shift]

        for base in range(0, count, width + 1):
            end, op = cell(base + width)
            require(end[1] >= count and op == programs[0], "bad EOF cell")
            finish = self.rows[end][:2]
            self.add(("table", base), finish, [cell(base + classes[b]) for b in ALPHABET])

    def decode(self):
        if self.text.startswith("static DATA:"):
            self.table()
        self.expect("let mut r=[0usize;")
        n = self.number()
        require(n <= 256 and self.bank in (None, n), "inconsistent bank")
        self.bank = n
        self.expect("];\n")
        if self.take("table(path,0,"):
            entry = ("table", self.number())
            self.expect(",&mut r)")
        else:
            entry = ("state", 0)
            self.expect("let mut state=0usize; let mut i=0usize;\n'_dispatch: loop {match state {\n")
            while not self.take("_=>unreachable!(),}}"):
                key = ("state", self.number())
                self.expect("=>{\n")
                self.block(key)
                self.expect("}\n")
        require(self.pos == len(self.text), "trailing Rust source")
        order = [entry] + [k for k in self.rows if k != entry]
        ids = {k: i for i, k in enumerate(order)}
        graph = []
        for k in order:
            winner, values, edges = self.rows[k]
            graph.append([n, winner, values, [[ids[dest], op] for dest, op in edges]])
        return graph
