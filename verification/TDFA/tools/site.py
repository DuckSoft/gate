"""Check each tagged host in one configured Cargo build."""
import json
from pathlib import Path
import subprocess
import sys

from certify import write
from decode import Decoder, require


def check(root, lean, expected):
    hosts = (root / "hosts").read_text().splitlines()
    require(expected > 0 and len(hosts) == expected, "host count differs from Nix")
    proof = root / "certificate.json"
    checked = 0
    for i, kind in enumerate(hosts):
        reference, body = root / f"{i}.json", root / f"{i}.rs"
        if kind == "plain":
            require(not reference.exists() and not body.exists(), "unexpected tagged data")
            continue
        require(kind == "tagged", f"unknown selector kind for host {i}")
        print(f"Checking TDFA for host {i}", flush=True)
        groups, raw = json.loads(reference.read_bytes())
        machine = Decoder(body.read_bytes().decode("ascii")).decode()
        write(proof, groups, raw, machine)
        subprocess.run(["lean", "-DwarningAsError=true", "--run", lean, "accept", proof], check=True)
        checked += 1
    print(f"Checked {checked} tagged host(s). Skipped {len(hosts) - checked} plain host(s).")


if __name__ == "__main__":
    check(Path(sys.argv[1]), sys.argv[2], int(sys.argv[3]))
