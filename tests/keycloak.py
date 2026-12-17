"""Sign in with the disposable VM user and exercise both route policies."""

from html.parser import HTMLParser
from http.cookiejar import CookieJar
import ssl
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import build_opener, HTTPCookieProcessor, HTTPSHandler, Request


class LoginForm(HTMLParser):
    action = None

    def handle_starttag(self, tag, attrs):
        fields = dict(attrs)
        if tag == "form" and fields.get("id") == "kc-form-login":
            self.action = fields["action"]


app = "https://alternate.test:9446"
browser = build_opener(
    HTTPSHandler(context=ssl.create_default_context(cafile="/run/fixture/ca.pem")),
    HTTPCookieProcessor(CookieJar()),
)
page = browser.open(Request(app + "/", headers={"Accept": "text/html"}), timeout=30)
form = LoginForm()
form.feed(page.read().decode())
assert form.action and form.action.startswith("https://id.test:9447/realms/gate/")
login = urlencode({"username": "alex", "password": "fixture-only"}).encode()
result = browser.open(form.action, login, timeout=30)
assert result.status == 204 and result.url == app + "/"
try:
    browser.open(app + "/restricted", timeout=10)
except HTTPError as error:
    assert error.code == 403
else:
    raise AssertionError("Expected the admin policy to deny the audit user")
