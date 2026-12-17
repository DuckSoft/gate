"""Exercise independent browsers against the VM's local OIDC issuer."""

import json
import re
import time
from pathlib import Path
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from threading import Barrier

APP = "https://app.test:9443"
LOGOUT = APP + "/_gate/oidc/logout"
BROWSERS = range(8)


def request(i, url, *args, status=200, save=False):
    jar = f"/tmp/browser-{i}.cookies"
    cmd = [
        "curl",
        "-sS",
        "--max-time",
        "20",
        "--cacert",
        "/run/fixture/ca.pem",
        "-b",
        jar,
        "-w",
        "\\n%{response_code}\\n%{redirect_url}",
    ]
    if save:
        cmd.extend(["-c", jar])
    result = subprocess.check_output([*cmd, *args, url], text=True)
    body, code, target = result.rsplit("\n", 2)
    assert int(code) == status, (i, code, status)
    return target if 300 <= status < 400 else body


def unavailable(i):
    ready.wait(timeout=10)
    request(i, APP + "/_gate/oidc/start", status=503)


def login(i):
    original = f"{APP}/work?browser={i}"
    auth = request(i, original, "-H", "Accept: text/html", status=302, save=True)
    assert auth.startswith("https://id.test:9444/authorize?")
    callback = request(i, auth, "-H", f"X-Fixture-User: operator-{i}", status=302)
    assert callback.startswith(APP + "/_gate/oidc/callback?")
    # All authorization flows must be in flight before any callback lands.
    ready.wait(timeout=30)
    assert request(i, callback, status=303, save=True) == original
    check_identity(i)


def check_identity(i):
    assert request(i, APP + "/api") == f"operator-{i}", i


def mixed(i):
    if i % 2 == 0:
        page = request(i, LOGOUT)
        csrf = re.search("value='([^']+)'", page)
        assert csrf
    ready.wait(timeout=30)
    if i % 2 == 0:
        request(
            i,
            LOGOUT,
            "-H",
            f"Origin: {APP}",
            "-d",
            f"csrf={csrf[1]}",
            status=204,
            save=True,
        )
    else:
        for _ in range(4):
            check_identity(i)


def verify(i):
    if i % 2 == 0:
        request(i, APP + "/api", status=401)
    else:
        check_identity(i)


ROOT = Path("/run/fixture")
SHARED = "https://shared.test:9443"
API = APP + "/api"


def shared_apps(i):
    # One cookie jar per browser, two pending apps per jar. Complete the
    # callbacks in reverse order so the latest start cannot stand in for both.
    browser = f"shared-{i}"
    sites = [SHARED, "https://second.test:9443"]
    pending = []
    for index, site in enumerate(sites):
        original = f"{site}/work?app={index}&browser={i}"
        auth = request(browser, original, "-H", "Accept: text/html", status=302, save=True)
        subject = f"operator-{i}-{index}"
        callback = request(browser, auth, "-H", f"X-Fixture-User: {subject}", status=302)
        assert callback.startswith("https://central.test:9443/oauth2/callback?")
        pending.append((site, original, callback, subject))
    ready.wait(timeout=30)
    for site, original, callback, subject in reversed(pending):
        handoff = request(browser, callback, status=303, save=True)
        assert handoff.startswith(site + "/_gate/oidc/callback?")
        assert request(browser, handoff, status=303, save=True) == original
    for site, original, _, subject in pending:
        assert request(browser, original) == subject
        assert json.loads(request(browser, site + "/inspect"))["subject"] == subject


def renewed(name):
    marker = ROOT / f"renewed-{name}"
    return len(marker.read_bytes()) if marker.exists() else 0


def new_session(name):
    site = SHARED if name == "shared" else APP
    assert request(name, site + "/work", "-L", "-H", "Accept: text/html",
                   "-H", f"X-Fixture-User: {name}", save=True) == name
    assert renewed(name) == 0


def parallel_refresh(i):
    ready.wait(timeout=10)
    # TCP and QUIC readers share the same renewal.
    transport = "--http3-only" if i % 2 else "--http1.1"
    assert request("rotate", API, transport) == "rotate"


def wait_for_refresh(name):
    deadline = time.monotonic() + 6
    while not renewed(name):
        assert time.monotonic() < deadline, name
        time.sleep(0.025)


def typed_claims(pool):
    finance = APP + "/finance"
    for name in ["owner", "bad-department", "mixed-team"]:
        new_session(name)
        request(name, finance, status=200 if name == "owner" else 403)
        assert (ROOT / f"info-{name}").read_bytes() == b"x"

    for name, status in [
        ("bad-sub", 401), ("info-busy", 503), ("info-large", 401),
        ("token-busy", 503), ("token-large", 401),
    ]:
        request(name, APP + "/work", "-L", "-H", "Accept: text/html",
                "-H", f"X-Fixture-User: {name}", save=True, status=status)
        request(name, API, status=401)
    names = ["lost-team", "narrowed", "reduced", "wrong-info", "info-outage"]
    list(pool.map(new_session, names))
    for name in names:
        request(name, finance, status=403 if name == "narrowed" else 200)
    time.sleep(7)
    for name in ["lost-team", "narrowed", "reduced"]:
        request(name, finance, status=403)
        assert request(name, API) == name
        assert (ROOT / f"info-{name}").read_bytes() == b"xx"
    request("wrong-info", API, status=401)
    request("wrong-info", API, status=401)
    assert renewed("wrong-info") == 1
    # A transient UserInfo failure follows a successful rotation. Only
    # the new grant can complete the next renewal, even across restart.
    request("info-outage", finance, status=503)
    request("info-outage", finance, status=503)
    assert renewed("info-outage") == 1


def refresh(pool):
    invalid = [
        "revoked", "other-subject", "bad-nonce", "missing-id", "changed-auth-time", "missing-azp",
        "malformed-id", "null-scope",
    ]
    cleared = ["no-groups", "bad-groups", "empty-groups"]
    list(pool.map(new_session, invalid + cleared + [
        "no-grant", "groups", "unavailable", "rotate", "reuse", "shared", "race", "socket", "disconnect",
    ]))
    csrf = re.search("value='([^']+)'", request("race", LOGOUT))[1]
    # No renewal work is scheduled until a request actually needs it.
    time.sleep(7)
    assert not list(ROOT.glob("renewed-*"))
    request("no-grant", API, status=401)
    assert renewed("no-grant") == 0
    list(pool.map(parallel_refresh, BROWSERS))
    assert renewed("rotate") == 1
    assert (ROOT / "info-rotate").read_bytes() == b"xx"
    assert request("reuse", API) == "reuse"
    shared = json.loads(request("shared", SHARED + "/inspect", "--http3-only"))
    assert shared["subject"] == "shared"
    assert renewed("shared") == 1

    # An expired identity can also renew during an authenticated upgrade.
    subprocess.run([
        "curl", "-sS", "--http1.1", "--max-time", "10", "--cacert", "/run/fixture/ca.pem",
        "-b", "/tmp/browser-socket.cookies", "-H", "Connection: Upgrade",
        "-H", "Upgrade: websocket", "-H", "Sec-WebSocket-Version: 13",
        "-H", "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==", "-H", f"Origin: {APP}",
        "-o", "/tmp/upgrade-frame", APP + "/protected-ws",
    ], check=True)
    assert Path("/tmp/upgrade-frame").read_bytes() == bytes([0x81, 2]) + b"ok"
    assert renewed("socket") == 1

    request("groups", API, status=403)
    request("groups", APP + "/admin")
    request("groups", APP + "/admin-view/report", status=302)
    assert renewed("groups") == 1
    for name in cleared:
        request(name, API, status=403)
        request(name, APP + "/admin-view/report", status=403)
        assert request(name, APP + "/signed-in") == name
        assert renewed(name) == 1
    for name in invalid:
        request(name, API, status=401)
        request(name, API, status=401)
        assert renewed(name) == 1

    (ROOT / "issuer-down").touch()
    request("unavailable", API, status=503)
    request("unavailable", API, status=503)
    assert renewed("unavailable") == 1
    (ROOT / "issuer-down").unlink()

    # Logout must remain local, even if a renewal is waiting on the issuer.
    waiting = pool.submit(request, "race", API, status=401)
    wait_for_refresh("race")
    request("race", LOGOUT, "-H", f"Origin: {APP}", "-d", f"csrf={csrf}", status=204)
    (ROOT / "release-race").touch()
    waiting.result()
    request("race", API, status=401)

    # Losing the initiating stream must not lose the replacement grant.
    client = subprocess.Popen([
        "curl", "-sS", "--http3-only", "--cacert", "/run/fixture/ca.pem",
        "-b", "/tmp/browser-disconnect.cookies", API,
    ])
    try:
        wait_for_refresh("disconnect")
    finally:
        client.terminate()
        client.wait(timeout=5)
        (ROOT / "release-disconnect").touch()
    assert request("disconnect", API) == "disconnect"
    assert renewed("disconnect") == 1

    time.sleep(4)
    assert request("unavailable", API) == "unavailable"
    assert renewed("unavailable") == 2


def after_restart():
    time.sleep(7)
    for name in ["rotate", "reuse"]:
        assert request(name, API) == name
        assert renewed(name) == 2
    request("race", API, status=401)
    request("groups", API, status=403)


ready = Barrier(len(BROWSERS))
with ThreadPoolExecutor(max_workers=len(BROWSERS)) as pool:
    if sys.argv[1] == "claims":
        typed_claims(pool)
        sys.exit(0)
    if sys.argv[1] == "retry":
        time.sleep(4)
        assert request("info-outage", APP + "/finance") == "info-outage"
        assert renewed("info-outage") == 2
        sys.exit(0)
    if sys.argv[1] == "refresh":
        refresh(pool)
        sys.exit(0)
    if sys.argv[1] == "rotated":
        after_restart()
        sys.exit(0)
    if sys.argv[1] == "outage":
        list(pool.map(unavailable, BROWSERS))
        sys.exit(0)
    if sys.argv[1] == "shared":
        list(pool.map(shared_apps, BROWSERS))
        sys.exit(0)
    if sys.argv[1] == "login":
        list(pool.map(login, BROWSERS))
        # Two concurrent readers per browser, followed by mixed reads and logouts.
        list(pool.map(check_identity, [i for i in BROWSERS for _ in range(2)]))
        list(pool.map(mixed, BROWSERS))
    list(pool.map(verify, BROWSERS))
