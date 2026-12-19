"""Materialize an immutable web tree and its HTTP representations."""
from collections import deque
import gzip
import hashlib
import json
import mimetypes
import os
from pathlib import Path
import shutil
import stat

root = Path(os.environ["source"])
out = Path(os.environ["out"])
store = Path(os.environ["storeDir"])
allowed = set(Path(os.environ["allowedPaths"]).read_text().splitlines())
encodings = os.environ["encodings"].split()
mime = mimetypes.MimeTypes()
for suffix in (".js", ".mjs"):
    mime.add_type("text/javascript", suffix)
mime.add_type("application/wasm", ".wasm")


def resolve(parent, name):
    """Walk from a resolved directory. Check every output before entering it."""
    pending = deque([name])
    links = 0
    while pending:
        part = pending.popleft()
        if part.startswith("/"):
            if not part.startswith(f"{store}/"):
                raise ValueError(f"Outside Gate asset closure: {part}")
            parent = store
            part = part[len(str(store)) + 1:]
        if "/" in part:
            first, *rest = part.split("/")
            pending.extendleft(reversed(rest))
            part = first
        if part in ("", "."):
            continue
        if part == "..":
            if parent == store:
                raise ValueError("Outside Gate asset closure")
            parent = parent.parent
            continue
        item = parent / part
        if parent == store and str(item) not in allowed:
            raise ValueError(f"Outside Gate asset closure: {item}")
        mode = item.lstat().st_mode
        if stat.S_ISLNK(mode):
            links += 1
            if links > 40:
                raise ValueError(f"Loop or too many Gate asset symlinks: {item}")
            pending.appendleft(os.readlink(item))
        else:
            if pending and not stat.S_ISDIR(mode):
                raise NotADirectoryError(item)
            parent = item
    if parent == store:
        raise ValueError("Cannot serve the Nix store directory")
    return parent


def materialize(logical, source, dest, ancestors):
    # Track only active directories. Two links may publish the same subtree.
    mode = source.lstat().st_mode
    if stat.S_ISDIR(mode):
        if source in ancestors:
            raise ValueError(f"Directory cycle at {logical}")
        dest.mkdir()
        parents = ancestors | {source}
        for child in sorted(source.iterdir()):
            name = child.name
            name.encode("utf-8", errors="strict")
            if any(c in "%\\" or ord(c) < 32 or ord(c) == 127 for c in name):
                raise ValueError(f"Unrepresentable asset path: {logical / name}")
            target = resolve(source, name)
            yield from materialize(logical / name, target, dest / name, parents)
    elif stat.S_ISREG(mode):
        sha = hashlib.sha256()
        with source.open("rb") as src, dest.open("xb") as dst:
            for chunk in iter(lambda: src.read(131072), b""):
                sha.update(chunk)
                dst.write(chunk)
        yield logical, dest, sha.hexdigest()
    else:
        raise ValueError(f"Unsupported file in Gate asset tree: {logical}")


def compressor(encoding):
    if encoding == "br":
        import brotli
        return brotli.Compressor(quality=6)
    from compression import zstd
    return zstd.ZstdCompressor(level=9)


def compress(path, encoding, tmp):
    with path.open("rb") as src, tmp.open("wb") as dst:
        if encoding == "gzip":
            with gzip.GzipFile(filename="", fileobj=dst, mode="wb", mtime=0, compresslevel=6) as gz:
                shutil.copyfileobj(src, gz)
        else:
            codec = compressor(encoding)
            for chunk in iter(lambda: src.read(131072), b""):
                dst.write(codec.process(chunk) if encoding == "br" else codec.compress(chunk))
            dst.write(codec.finish() if encoding == "br" else codec.flush(codec.FLUSH_FRAME))


def compressed(path, size):
    tmp = out / "tmp"
    for encoding in encodings:
        compress(path, encoding, tmp)
        length = tmp.stat().st_size
        if length >= size:
            tmp.unlink()
            continue
        with tmp.open("rb") as f:
            sha = hashlib.file_digest(f, "sha256").hexdigest()
        tmp.replace(out / "encoded" / sha)
        yield [encoding, length, sha]


(out / "encoded").mkdir(parents=True)
rows = []
cache = {}
for logical, path, digest in materialize(root, resolve(store, str(root)), out / "identity", set()):
    key = "" if logical == root else logical.relative_to(root).as_posix()
    media, coding = mime.guess_type(logical.name, strict=False)
    if not media or coding:
        media = "application/octet-stream"
    size = path.stat().st_size
    variants = [["identity", size, digest]]
    if media.startswith("text/") or media in {
        "application/javascript", "application/json", "application/xml",
        "application/wasm", "image/svg+xml",
    }:
        if digest not in cache:
            cache[digest] = list(compressed(path, size))
        variants.extend(cache[digest])
    rows.append([key, media, variants])

# Directory traversal order differs from the ordering used by Rust binary search.
rows.sort(key=lambda row: row[0])
with (out / "manifest").open("w", encoding="utf-8") as stream:
    json.dump([1, rows], stream, ensure_ascii=False, separators=(",", ":"))
