"""Fixed-work HTTP/2 benchmark. Runs inside a disposable NixOS guest."""

import json
import ssl
import statistics
import subprocess
import time
from http.cookiejar import CookieJar
from pathlib import Path
from urllib.request import HTTPCookieProcessor, HTTPSHandler, Request, build_opener

CGROUP = Path("/sys/fs/cgroup/system.slice/gate.service")
PID = (CGROUP / "cgroup.procs").read_text().strip()
STATUS = Path("/proc") / PID / "status"
ROUNDS = 3


def cpu_us():
    fields = dict(
        line.split() for line in (CGROUP / "cpu.stat").read_text().splitlines()
    )
    return int(fields["usage_usec"])


def rss_mib():
    for line in STATUS.read_text().splitlines():
        if line.startswith("VmRSS:"):
            return round(int(line.split()[1]) / 1024, 2)
    raise RuntimeError("Gate RSS unavailable")


def sign_in(url):
    # Only the disposable issuer and guest CA participate in this workload.
    context = ssl.create_default_context(cafile="/run/fixture/ca.pem")
    jar = CookieJar()
    browser = build_opener(HTTPSHandler(context=context), HTTPCookieProcessor(jar))
    login = Request("https://app.test:9443/work", headers={"Accept": "text/html"})
    with browser.open(login, timeout=15) as response:
        assert response.read() == b"verified-operator"
    target = Request(url)
    jar.add_cookie_header(target)
    return ["-H", "cookie: " + target.get_header("Cookie")]


def batch(url, count, status, size, headers):
    log = Path("/tmp/h2load.tsv")
    log.unlink(missing_ok=True)
    command = [
        "h2load",
        "--alpn-list=h2",
        f"--log-file={log}",
        "-c",
        "8",
        "-m",
        "4",
        "-t",
        "2",
        "-n",
        str(count),
        *headers,
        url,
    ]
    before = cpu_us()
    start = time.monotonic()
    output = subprocess.check_output(command, text=True, timeout=45)
    elapsed = time.monotonic() - start
    cpu = cpu_us() - before
    # h2load can exit successfully with failed streams or unexpected statuses.
    assert "Application protocol: h2" in output, output
    assert f"{count} succeeded, 0 failed, 0 errored, 0 timeout" in output, output
    assert f"({count * size}) data" in output, output
    durations = []
    for row in log.read_text().splitlines():
        _, code, duration = row.split()[:3]
        assert int(code) == status, (url, code)
        durations.append(int(duration))
    assert len(durations) == count, output
    durations.sort()
    return {
        "req_s": round(count / elapsed),
        "p50_ms": statistics.median(durations) / 1000,
        "p95_ms": durations[count * 95 // 100 - 1] / 1000,
        "p99_ms": durations[count * 99 // 100 - 1] / 1000,
        "gate_cpu_us_per_req": round(cpu / count, 2),
        "gate_cpu_cores": round(cpu / (elapsed * 1e6), 2),
        "rss_after_mib": rss_mib(),
    }


report = {
    "clock": Path("/sys/devices/system/clocksource/clocksource0/current_clocksource")
    .read_text()
    .strip(),
    "rss_idle_mib": rss_mib(),
}
session = None
for name, url, count, code, size in [
    ("local", "https://alternate.test:9446/", 40000, 204, 0),
    ("capture", "https://app.test:9443/move/item", 40000, 302, 0),
    ("proxy", "https://app.test:9443/strip/bulk", 2000, 200, 131072),
    ("login", "https://app.test:9443/signed-in", 2000, 200, len(b"verified-operator")),
    ("iap", "https://app.test:9443/api", 2000, 200, len(b"verified-operator")),
    ("claims", "https://app.test:9443/finance", 2000, 200, len(b"verified-operator")),
]:
    headers = []
    if name in ("login", "iap", "claims"):
        # Compare selectors and login-only access on the same persisted identity.
        session = session or sign_in(url)
        headers = session
    issuer = Path("/run/fixture/issuer-requests")
    if headers:
        calls = issuer.stat().st_size
    batch(url, count // 10, code, size, headers)
    runs = [batch(url, count, code, size, headers) for _ in range(ROUNDS)]
    if headers:
        assert issuer.stat().st_size == calls, "unexpected issuer request during IAP load"
    report[name] = {
        "requests_per_round": count,
        "median": {key: statistics.median(r[key] for r in runs) for key in runs[0]},
        "rounds": runs,
    }

time.sleep(2)
report["rss_after_idle_mib"] = rss_mib()
report["gate_cgroup_peak_mib"] = round(
    int((CGROUP / "memory.peak").read_text()) / 2**20, 2
)
assert (CGROUP / "cgroup.procs").read_text().strip() == PID, "Gate restarted"
print(json.dumps(report, indent=2))
