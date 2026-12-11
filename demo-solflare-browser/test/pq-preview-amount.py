#!/usr/bin/env python3
"""Preview mode amounts. The preview page (?preview=1) loads no config, so it must use the same
SOL display as the real page: amounts in SOL with 0.001 SOL steps. Headless Chrome with local files."""
import pathlib, sys
from urllib.parse import urlsplit
from playwright.sync_api import sync_playwright

WEB = pathlib.Path(__file__).resolve().parent.parent / "web"
CHROME = pathlib.Path("/Applications/Google Chrome.app/Contents/MacOS/Google Chrome")

def serve_preview(route):
    url = urlsplit(route.request.url)
    path = (WEB / (url.path.lstrip("/") or "index.html")).resolve()
    if url.hostname != "aspis.test" or not path.is_relative_to(WEB) or not path.is_file():
        return route.abort()
    route.fulfill(path=path)


def main():
    fails = []
    with sync_playwright() as p:
        b = p.chromium.launch(headless=True, executable_path=str(CHROME)) if CHROME.exists() else p.chromium.launch(headless=True)
        page = b.new_page()
        page.route("**/*", serve_preview)
        page.goto("https://aspis.test/?preview=1")
        page.locator("#preview-badge").wait_for(state="visible")
        page.locator("#key-warning").wait_for(state="visible")
        if "aspis.djbmaths.uk" not in page.locator("#key-warning").inner_text():
            fails.append("missing signing origin")
        page.click("#connect")
        page.locator("#v-home").wait_for(state="visible")
        page.click("#open-shield")
        page.locator("#deposit-amount").wait_for(state="visible")
        box, hint = page.locator("#deposit-amount"), page.locator("#deposit-hint")
        for value, accepted, needle in [("0.5", True, None), ("0.001", True, None), ("2.5", True, None), ("1", True, None),
                                        ("0.0005", False, "0.001 SOL"), ("0", False, "0.001 SOL"), ("abc", False, None)]:
            box.fill(value); box.dispatch_event("input"); page.wait_for_timeout(150)
            h = hint.inner_text().strip()
            ok = h == ""
            print(f"  {value!r:9} accepted={ok} hint={h!r}")
            if ok != accepted or (needle and needle not in h):
                fails.append(f"{value!r}: accepted={ok}, hint={h!r}")
        b.close()
    if fails:
        print("FAIL:", *fails, sep="\n  "); sys.exit(1)
    print("PASS preview amounts")

if __name__ == "__main__":
    main()
