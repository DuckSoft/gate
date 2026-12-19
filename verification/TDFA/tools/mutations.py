"""Exercise the certificate checker independently of the proposal algorithm."""
import json
from pathlib import Path
import re
import sys

from certify import propose, write
from decode import Decoder, require


def mutate(root, out):
    probes = []
    for label, fixture, kind, old, new, path in [
        ("winner", "host", "native", "RouteId(6)", "RouteId(5)", "/v1/doc/x"),
        ("swap", "moves", "native", "=(r[1],r[0],);", "=(r[1],r[1],);", "/o"),
        ("clear", "moves", "native", "=(0,0,);", "=(r[0],0,);", "/a"),
        ("early-end", "quotient", "native", "path.len()+1", "r[0]", "/ap/abc"),
        ("absence", "quotient", "native", "(0,0),", "(r[0],r[0]),", "/"),
        # Replace the move entering a terminal cell with the identity.
        ("packed", "quotient", "table_only", r'b"\r', r'b"\x05', "/"),
        ("class", "moves", "table_only", None, None, "/a"),
        ("handoff", "host", "mixed", None, None, "/ap/x"),
    ]:
        site = root / fixture
        groups, raw = json.loads((site / "raw.json").read_bytes())
        body = (site / f"{kind}.rs").read_bytes().decode("ascii")
        if label == "class":
            match = re.search(r"static CLASS: .*? = \[([\d, ]+)\];", body)
            old = match[1]
            classes = old.split(", ")
            classes[ord("a")] = classes[ord("b")]
            new = ", ".join(classes)
        elif label == "handoff":
            jumps = sorted(set(re.findall(r"return table\(path,i,\d+,&mut r\);", body)))
            require(len(jumps) == 2, "expected two handoffs")
            changed = re.sub(r"return table\(path,i,\d+,&mut r\);",
                             lambda m: jumps[1 - jumps.index(m[0])], body)
        if label != "handoff":
            changed = body.replace(old, new)
        require(changed != body, f"no mutation for {label}")
        write(out / f"{label}.json", groups, raw, Decoder(changed).decode())
        # Ensure the altered module still compiles and really changes an answer.
        probes.append(f"""
        {{
            fn original(path: &[u8]) -> Option<(RouteId, Spans)> {{ {body} }}
            fn changed(path: &[u8]) -> Option<(RouteId, Spans)> {{ {changed} }}
            assert_ne!(original(b"{path}"), changed(b"{path}"), "{label}");
        }}""")

    (out / "witness.rs").write_text("""
        #![allow(dead_code, unused_assignments, unused_mut)]
        #[derive(Debug, PartialEq)] struct RouteId(u32);
        #[derive(Debug, PartialEq)] struct Spans(Vec<(usize, usize)>);
        impl Spans {
            fn new(pairs: &[(usize, usize)]) -> Self { Self(pairs.to_vec()) }
        }
        fn main() {
    """ + "".join(probes) + "\n}\n")


def forge(root, out):
    groups, raw = json.loads((root / "moves/raw.json").read_bytes())
    g = Decoder((root / "moves/native.rs").read_text()).decode()
    for name in ("root", "drop", "column", "next", "extra"):
        c = propose(raw, g)
        if name == "root":
            c.reverse()
        elif name == "drop":
            c[1][2].pop()
        elif name == "column":
            c[1][3].pop()
        elif name == "next":
            c[1][3][-1] = 0
        else:
            c[1][2].append((0, 1))
        write(out / f"bad-{name}.json", groups, raw, g, c)

    # Unknown templates must never be silently interpreted as a known operation.
    src = (root / "moves/table_only.rs").read_text()
    for changed in (src + "true", src.replace("i += 1", "i += 2"),
                    src.replace("from_le_bytes", "from_be_bytes")):
        try:
            Decoder(changed).decode()
        except ValueError:
            continue
        raise ValueError("accepted unsupported Rust syntax")


if __name__ == "__main__":
    mutate(Path(sys.argv[1]), Path(sys.argv[2]))
    forge(Path(sys.argv[1]), Path(sys.argv[2]))
