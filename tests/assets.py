"""Exercise the real listener without automatic decompression by the client."""
from compression import zstd
from hashlib import sha256
from http.client import HTTPConnection
import gzip


def request(path, status=200, method="GET", **fields):
    conn = HTTPConnection("127.0.0.1", 8099, timeout=5)
    headers = {"Host": "edge.test:8099", **fields}
    conn.request(method, path, headers=headers)
    res = conn.getresponse()
    body = res.read()
    conn.close()
    assert res.status == status, (path, headers, res.status, body[:40])
    return res.headers, body


assert request("/pub?a=b", 308)[0]["Location"] == "/pub/?a=b"
assert request("/one")[1] == b"hello"
request("/one/", 404)
request("/private/", 403)
assert request("/pub/sub/hello%20world.js")[1] == b"hello\n"
assert request("/pub/alias/hello%20world.js")[1] == b"hello\n"
direct, body = request("/direct")
assert body == b"hello\n" and direct["Cache-Control"] == "private, no-store"
raw = b"gate" * 2000
plain, body = request("/original/", **{"Accept-Encoding": "br, gzip"})
assert body == raw and not plain.get("Content-Encoding")
assert plain["ETag"] == '"' + sha256(raw).hexdigest() + '"'
assert request("/start")[1] == raw
assert request("/template")[1] == raw
assert request("/pub/")[1] == raw
assert request("/pub/path", Accept="text/html")[1] == raw
request("/pub/path", 404, Accept="text/html;q=0")
request("/pub/path.js", 404, Accept="text/html")
request("/pub/", 406, **{"Accept-Encoding": "*;q=0"})
request("/pub/", 405, "POST")
tags = set()
for coding in ["identity", "br", "gzip", "zstd"]:
    fields = {"Accept-Encoding": coding}
    h, data = request("/pub/", **fields)
    assert h.get("Content-Encoding", "identity") == coding
    assert h["Content-Type"] == "text/html" and h["Vary"] == "Accept-Encoding"
    assert h["Cache-Control"] == "no-cache"
    assert len(data) == int(h["Content-Length"])
    assert h["ETag"] == '"' + sha256(data).hexdigest() + '"'
    assert h["ETag"] not in tags
    if coding == "identity":
        original_tag = h["ETag"]
    else:
        request("/pub/", **fields, **{"If-None-Match": original_tag})
        request("/pub/", 412, **fields, **{"If-Match": original_tag})
    tags.add(h["ETag"])
    if coding == "gzip":
        assert gzip.decompress(data) == raw
    if coding == "zstd":
        assert zstd.decompress(data) == raw
    head, empty = request("/pub/", 200, "HEAD", **fields)
    assert not empty and head["Content-Length"] == h["Content-Length"]
    cached, empty = request("/pub/", 304, **fields, **{"If-None-Match": "W/" + h["ETag"]})
    assert not empty and cached["ETag"] == h["ETag"] and cached["Vary"] == h["Vary"]
    partial, part = request("/pub/", 206, Range="bytes=0-3", **fields)
    assert part == b"gate" and partial["Content-Range"] == "bytes 0-3/8000"
request("/pub/", 412, **{"If-Match": '"different"'})
