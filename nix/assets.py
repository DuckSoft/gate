"""Build a deterministic Gate manifest. Files remain separate store objects."""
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
encodings = os.environ["encodings"].split()
mime = mimetypes.MimeTypes()
for suffix in (".js", ".mjs"):
    mime.add_type("text/javascript", suffix)
mime.add_type("application/wasm", ".wasm")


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


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def files(path):
    mode = path.lstat().st_mode
    if stat.S_ISDIR(mode):
        for child in path.iterdir():
            yield from files(child)
    elif stat.S_ISREG(mode):
        yield path
    else:
        raise ValueError(f"Unsupported file or symlink in Gate asset tree: {path}")


for component in (*root.parents, root):
    if component.is_symlink():
        raise ValueError(f"Gate asset root traverses a symlink: {component}")
out.mkdir()
tmp = out / "tmp"
rows = []
for path in sorted(files(root), key=lambda p: p.as_posix()):
    key = "" if path == root else path.relative_to(root).as_posix()
    key.encode("utf-8", errors="strict")
    if any(c in "%\\" or ord(c) < 32 or ord(c) == 127 for c in key):
        raise ValueError(f"Unrepresentable asset path: {path}")
    media, coding = mime.guess_type(path.name, strict=False)
    if not media or coding:
        media = "application/octet-stream"
    size = path.stat().st_size
    variants = [["identity", size, digest(path)]]
    if media.startswith("text/") or media in {
        "application/javascript", "application/json", "application/xml",
        "application/wasm", "image/svg+xml",
    }:
        for encoding in encodings:
            compress(path, encoding, tmp)
            if tmp.stat().st_size < size:
                sha = digest(tmp)
                variants.append([encoding, tmp.stat().st_size, sha])
                tmp.replace(out / sha)
            else:
                tmp.unlink()
    rows.append([key, media, variants])
with (out / "manifest").open("w", encoding="utf-8") as stream:
    json.dump([1, rows], stream, ensure_ascii=False, separators=(",", ":"))
