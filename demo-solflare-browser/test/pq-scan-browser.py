#!/usr/bin/env python3
"""Headless Chrome + Playwright WebKit end-to-end tests for Aspis QR scan & photo paths.

Tests:
  - Chrome (fake 1920x1080 .y4m camera feeds):
    1. Default Chrome: inline attributes, 1920x1080 constraints, square guide, Alice decode, track stop.
    2. Forced vendored pure-JS qr@0.7.2: continuous focusMode, torch toggle (only when supported), Alice decode.
    3. Wrong QR (Solana Pay): rejected cleanly, torch hidden when unsupported, Close stops tracks.
    4. Refusal, simulated fullscreen takeover fallback, Take photo (screen-photo EXIF-6 JPEG & unreadable JPEG),
       Choose image (Bob + Solana Pay rejection), Paste (Carol), visibilitychange track stop.
  - Real Playwright WebKit (auto-uses PLAYWRIGHT_BROWSERS_PATH or /tmp/aspis-pw-webkit):
    W1. BarcodeDetector absent, static inline HTML attributes on <video>, photo input capture="environment".
    W2. Simulated native fullscreen takeover (webkitbeginfullscreen + displayed-size mismatch) stops tracks
        immediately, switches Take photo to default, and routes subsequent Scan taps to photo file chooser.
    W3. Photo path via real WebKit file chooser (Take photo with synthetic screen-photo EXIF-6 JPEG -> Alice,
        Choose image -> Bob, Solana Pay rejection, unreadable photo message), loopback-only, zero storage leaks.
"""
import io
import glob
import http.server
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import threading

import numpy as np
from PIL import Image, ImageFilter

# Allow auto-discovering scratch Playwright WebKit install outside the repo.
if not os.environ.get("PLAYWRIGHT_BROWSERS_PATH") and os.path.isdir("/tmp/aspis-pw-webkit"):
    os.environ["PLAYWRIGHT_BROWSERS_PATH"] = "/tmp/aspis-pw-webkit"

from playwright.sync_api import sync_playwright

REPO = pathlib.Path(__file__).resolve().parents[2]
WEB_DIR = REPO / "demo-solflare-browser" / "web"
KIT_DIR = REPO / "docs" / "pq-notes" / "phone-test"
VECTORS = json.loads((KIT_DIR / "test-addresses.json").read_text())["addresses"]
ALICE, BOB, CAROL = VECTORS[0], VECTORS[1], VECTORS[2]


def find_chromium_executable():
    env_path = os.environ.get("PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH")
    if env_path and os.path.exists(env_path):
        return env_path
    candidates = [
        "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
        *sorted(
            glob.glob(
                os.path.expanduser(
                    "~/Library/Caches/ms-playwright/chromium-*/chrome-mac*/Google Chrome for Testing.app/Contents/MacOS/Google Chrome for Testing"
                )
            ),
            reverse=True,
        ),
        *sorted(
            glob.glob(
                os.path.expanduser(
                    "~/.cache/ms-playwright/chromium-*/chrome-linux*/chrome"
                )
            ),
            reverse=True,
        ),
    ]
    for path in candidates:
        if os.path.exists(path):
            return path
    return None


def rgb_to_y4m(img_rgb, out_path, frames=15, fps=10):
    """Write an RGB uint8 numpy array (even WxH) as an I420 YUV4MPEG2 (.y4m) video."""
    h, w, _ = img_rgb.shape
    assert w % 2 == 0 and h % 2 == 0
    r = img_rgb[:, :, 0].astype(np.float32)
    g = img_rgb[:, :, 1].astype(np.float32)
    b = img_rgb[:, :, 2].astype(np.float32)

    y = np.clip(0.299 * r + 0.587 * g + 0.114 * b, 0, 255).astype(np.uint8)
    u_full = np.clip(-0.168736 * r - 0.331264 * g + 0.5 * b + 128.0, 0, 255)
    v_full = np.clip(0.5 * r - 0.418688 * g - 0.081312 * b + 128.0, 0, 255)
    u = u_full.reshape(h // 2, 2, w // 2, 2).mean(axis=(1, 3)).astype(np.uint8)
    v = v_full.reshape(h // 2, 2, w // 2, 2).mean(axis=(1, 3)).astype(np.uint8)

    frame_bytes = b"FRAME\n" + y.tobytes() + u.tobytes() + v.tobytes()
    header = f"YUV4MPEG2 W{w} H{h} F{fps}:1 Ip A1:1 C420jpeg\n".encode("ascii")
    with open(out_path, "wb") as f:
        f.write(header)
        for _ in range(frames):
            f.write(frame_bytes)


def frame_qr_image(qr_img, fw=1920, fh=1080, qr_size=760):
    canvas = Image.new("RGB", (fw, fh), (24, 24, 28))
    resized = qr_img.convert("RGB").resize((qr_size, qr_size), Image.Resampling.NEAREST)
    canvas.paste(resized, ((fw - qr_size) // 2, (fh - qr_size) // 2))
    return np.array(canvas)


def make_screen_photo_exif_jpeg(qr_img, out_path, orientation=6):
    """Build a realistic screen-photo JPEG (moire, refresh banding, blur, noise, EXIF orientation)."""
    fw, fh = 1600, 1200
    canvas = Image.new("RGB", (fw, fh), (28, 30, 36))
    qr_size = 640
    resized = qr_img.convert("RGB").resize((qr_size, qr_size), Image.Resampling.BILINEAR)
    canvas.paste(resized, ((fw - qr_size) // 2 + 40, (fh - qr_size) // 2 - 20))
    arr = np.array(canvas, dtype=np.float32)

    # RGB subpixel stripe modulation + horizontal refresh banding
    y_norm = np.linspace(0.0, 1.0, fh, dtype=np.float32)[:, None, None]
    band = 1.0 - 0.16 * (0.5 + 0.5 * np.sin(2.0 * np.pi * (4.0 * y_norm + 0.3)))
    arr = (24.0 + arr * 0.84) * band
    arr[:, 0::3, 0] *= 1.12
    arr[:, 1::3, 1] *= 1.12
    arr[:, 2::3, 2] *= 1.12
    im = Image.fromarray(np.clip(arr, 0, 255).astype(np.uint8)).filter(ImageFilter.GaussianBlur(radius=0.8))
    rng = np.random.default_rng(7)
    arr2 = np.clip(np.array(im, dtype=np.float32) + rng.normal(0, 6.0, arr.shape), 0, 255).astype(np.uint8)
    im = Image.fromarray(arr2)

    # Store rotated 90 deg CCW so EXIF Orientation=6 (90 CW) brings it back upright
    if orientation == 6:
        im = im.transpose(Image.Transpose.ROTATE_90)
    exif = im.getexif()
    exif[0x0112] = orientation
    im.save(out_path, format="JPEG", quality=76, subsampling=2, exif=exif)


def make_blank_jpeg(out_path):
    arr = np.full((600, 800, 3), 36, dtype=np.uint8)
    Image.fromarray(arr).save(out_path, format="JPEG", quality=80)


def make_qr_png_via_node(payload, out_png):
    script = f"""
import encodeQR from {json.dumps(str(WEB_DIR / "vendor/qr/index.js"))};
const mat = encodeQR({json.dumps(payload)}, 'raw');
console.log(JSON.stringify(mat));
"""
    raw = subprocess.check_output(["node", "--input-type=module", "-e", script], text=True)
    mat = json.loads(raw)
    n = len(mat)
    border = 4
    scale = 12
    side = (n + 2 * border) * scale
    arr = np.full((side, side, 3), 255, dtype=np.uint8)
    for y in range(n):
        for x in range(n):
            if mat[y][x]:
                y0 = (y + border) * scale
                x0 = (x + border) * scale
                arr[y0 : y0 + scale, x0 : x0 + scale] = 0
    im = Image.fromarray(arr)
    im.save(out_png)
    return im


MIME = {
    ".html": "text/html; charset=utf-8",
    ".js": "text/javascript; charset=utf-8",
    ".mjs": "text/javascript; charset=utf-8",
    ".css": "text/css; charset=utf-8",
    ".wasm": "application/wasm",
    ".json": "application/json",
    ".png": "image/png",
    ".jpg": "image/jpeg",
    ".txt": "text/plain; charset=utf-8",
}


class StaticHandler(http.server.BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        pass

    def do_GET(self):
        rel = self.path.split("?", 1)[0].lstrip("/") or "index.html"
        target = (WEB_DIR / rel).resolve()
        if not str(target).startswith(str(WEB_DIR.resolve())) or not target.is_file():
            self.send_response(404)
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        body = target.read_bytes()
        ctype = MIME.get(target.suffix.lower(), "application/octet-stream")
        self.send_response(200)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)


class LocalServer(http.server.ThreadingHTTPServer):
    request_queue_size = 64
    allow_reuse_address = True


def start_server():
    httpd = LocalServer(("127.0.0.1", 0), StaticHandler)
    port = httpd.server_address[1]
    thread = threading.Thread(target=httpd.serve_forever, daemon=True)
    thread.start()
    return httpd, port


TRACK_INSTRUMENT_JS = """
(() => {
  window.__scanTest = { getUserMediaCalls: [], tracks: [], appliedConstraints: [] };
  const orig = navigator.mediaDevices && typeof navigator.mediaDevices.getUserMedia === 'function'
    ? navigator.mediaDevices.getUserMedia.bind(navigator.mediaDevices)
    : null;
  const wrappedGetUserMedia = async (constraints) => {
    window.__scanTest.getUserMediaCalls.push(JSON.parse(JSON.stringify(constraints || {})));
    if (window.__scanTestForceError) {
      const e = new DOMException('Permission denied', window.__scanTestForceError);
      throw e;
    }
    let stream;
    if (window.__scanTestMockStream || !orig) {
      const c = document.createElement('canvas');
      c.width = 640; c.height = 480;
      const ctx = c.getContext('2d');
      ctx.fillStyle = '#222'; ctx.fillRect(0, 0, 640, 480);
      stream = c.captureStream(10);
      for (const t of stream.getVideoTracks()) {
        if (window.__scanTestCaps) t.getCapabilities = () => window.__scanTestCaps;
        t.applyConstraints = async (cc) => { window.__scanTest.appliedConstraints.push(JSON.parse(JSON.stringify(cc))); };
      }
    } else {
      stream = await orig(constraints);
      for (const t of stream.getVideoTracks()) {
        if (window.__scanTestCaps) {
          t.getCapabilities = () => window.__scanTestCaps;
        }
        const origApply = typeof t.applyConstraints === 'function' ? t.applyConstraints.bind(t) : null;
        t.applyConstraints = async (c) => {
          window.__scanTest.appliedConstraints.push(JSON.parse(JSON.stringify(c)));
          if (window.__scanTestCaps) return;
          if (origApply) return origApply(c);
        };
      }
    }
    for (const t of stream.getTracks()) window.__scanTest.tracks.push(t);
    return stream;
  };
  Object.defineProperty(navigator, 'mediaDevices', {
    configurable: true,
    get: () => ({ getUserMedia: wrappedGetUserMedia }),
  });
})();
"""


def open_send_view(page, url):
    requests = []
    errors = []
    page.on("request", lambda req: requests.append(req.url))
    page.on("pageerror", lambda err: errors.append(str(err)))
    page.on("console", lambda msg: errors.append(f"console.{msg.type}: {msg.text}") if msg.type == "error" else None)
    page.goto(url, wait_until="networkidle")
    page.locator("#preview-badge").wait_for(state="visible", timeout=5000)
    page.locator("#connect").click()
    page.locator("#open-send").wait_for(state="visible", timeout=10000)
    page.locator("#open-send").click()
    page.locator("#scan-address").wait_for(state="visible", timeout=5000)
    return requests


def assert_loopback_only(requests):
    bad = [u for u in requests if not (u.startswith("http://127.0.0.1:") or u.startswith("data:") or u.startswith("blob:"))]
    assert not bad, f"Unexpected non-loopback network requests: {bad}"


def assert_no_address_stored(page, address, fp):
    stored = page.evaluate("""() => {
      const dump = (s) => Object.keys(s).map(k => k + '=' + s.getItem(k)).join('\\n');
      return {
        text: dump(localStorage) + '\\n' + dump(sessionStorage),
        lsLen: localStorage.length,
        ssLen: sessionStorage.length,
      };
    }""")
    assert address not in stored["text"], "Decoded address leaked into web storage!"
    assert fp not in stored["text"], "Fingerprint leaked into web storage!"
    assert stored["lsLen"] == 0 and stored["ssLen"] == 0, f"Unexpected web storage writes: {stored}"


EMBEDDED_HINT_TEXT = "Opens your camera to take one photo of the code"
OFFER_BTN_TEXT = "Not reading? Take a photo instead"
IPHONE_WKWEBVIEW_UA = (
    "Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) "
    "AppleWebKit/605.1.15 (KHTML, like Gecko) Mobile/15E148"
)
ANDROID_WEBVIEW_UA = (
    "Mozilla/5.0 (Linux; Android 14; Pixel 8 Build/AP1A.240505.005; wv) "
    "AppleWebKit/537.36 (KHTML, like Gecko) Version/4.0 Chrome/125.0.6422.165 Mobile Safari/537.36"
)
SOLFLARE_IOS_UA = (
    "Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) "
    "AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Mobile/15E148 Safari/604.1 Solflare/1.18.0"
)


def assert_inline_video_and_controls(page):
    info = page.evaluate("""() => {
      const v = document.querySelector('#qr-video');
      const photoIn = document.querySelector('#qr-photo-file');
      return {
        playsinlineAttr: v.hasAttribute('playsinline'),
        webkitPlaysinlineAttr: v.hasAttribute('webkit-playsinline'),
        mutedAttr: v.hasAttribute('muted'),
        autoplayAttr: v.hasAttribute('autoplay'),
        disablePipAttr: v.hasAttribute('disablepictureinpicture'),
        controlsAttr: v.hasAttribute('controls'),
        controlsProp: v.controls,
        playsInlineProp: v.playsInline,
        photoType: photoIn.type,
        photoAccept: photoIn.getAttribute('accept'),
        photoCapture: photoIn.getAttribute('capture'),
      };
    }""")
    assert info["playsinlineAttr"] is True
    assert info["webkitPlaysinlineAttr"] is True
    assert info["mutedAttr"] is True
    assert info["autoplayAttr"] is True
    assert info["disablePipAttr"] is True
    assert info["controlsAttr"] is False
    assert info["controlsProp"] is False
    assert info["playsInlineProp"] is True
    assert info["photoType"] == "file"
    assert info["photoAccept"] == "image/*"
    assert info["photoCapture"] == "environment"
    assert page.locator("#scan-address").is_visible()
    assert page.locator("#take-qr-photo").is_visible()
    assert page.locator("#choose-qr-image").is_visible()
    assert page.locator("#paste-pq").is_visible()


def launch_chrome(p, chrome_exe, y4m_path):
    return p.chromium.launch(
        executable_path=chrome_exe,
        headless=True,
        args=[
            "--use-fake-device-for-media-stream",
            "--use-fake-ui-for-media-stream",
            f"--use-file-for-fake-video-capture={y4m_path}",
            "--autoplay-policy=no-user-gesture-required",
        ],
    )


def run_webkit_tests(p, base_url, alice_screen_jpg, bob_png, sol_pay_png, blank_jpg):
    wk_exe = p.webkit.executable_path
    if not os.path.exists(wk_exe):
        print(f"SKIP WebKit: executable not found at {wk_exe}")
        return False

    print(f"ENV webkit={wk_exe}")
    browser = p.webkit.launch(headless=True)
    try:
        # ---- WebKit W1 & W2: Attributes, BarcodeDetector absent, simulated native fullscreen takeover ----
        ctx = browser.new_context()
        page = ctx.new_page()
        page.add_init_script("window.__scanTestMockStream = true;")
        page.add_init_script(TRACK_INSTRUMENT_JS)
        reqs = open_send_view(page, base_url)

        has_bd = page.evaluate("() => typeof window.BarcodeDetector")
        assert has_bd == "undefined", f"Expected no BarcodeDetector in WebKit, got {has_bd}"
        assert_inline_video_and_controls(page)

        # Open scanner with mocked live stream and simulate iOS WKWebView native fullscreen takeover
        page.locator("#scan-address").click()
        page.locator("#qr-scanner").wait_for(state="visible", timeout=5000)
        page.wait_for_function("() => window.__scanTest.tracks.some(t => t.readyState === 'live')", timeout=5000)

        # Verify guide sentence is shown
        guide_txt = page.locator("#qr-status").text_content().strip()
        assert guide_txt == "Fill the square with the code", f"Unexpected guide text: {guide_txt}"

        # Fire webkitbeginfullscreen (exact iOS WKWebView native player takeover event)
        page.evaluate("() => document.querySelector('#qr-video').dispatchEvent(new Event('webkitbeginfullscreen'))")
        page.locator("#qr-scanner").wait_for(state="hidden", timeout=5000)
        page.locator("#pq-msg").wait_for(state="visible", timeout=5000)

        fb = page.evaluate("""() => ({
          msg: document.querySelector('#pq-msg').textContent.trim(),
          states: window.__scanTest.tracks.map(t => t.readyState),
          srcNull: document.querySelector('#qr-video').srcObject === null,
          photoDefault: document.querySelector('#take-qr-photo').classList.contains('photo-default'),
          dataDefault: document.querySelector('#take-qr-photo').dataset.default,
        })""")
        assert "Take photo" in fb["msg"], f"Unexpected fallback msg: {fb['msg']}"
        assert len(fb["states"]) >= 1 and all(s == "ended" for s in fb["states"]), f"Tracks not stopped: {fb['states']}"
        assert fb["srcNull"] is True
        assert fb["photoDefault"] is True and fb["dataDefault"] == "photo"

        # Subsequent tap on Scan address opens the photo file chooser directly (no re-opening fullscreen video)
        with page.expect_file_chooser(timeout=5000) as fc_info:
            page.locator("#scan-address").click()
        assert fc_info.value is not None

        # Also test displayed-size mismatch takeover detection on a fresh WebKit page
        page2 = ctx.new_page()
        page2.add_init_script("window.__scanTestMockStream = true;")
        page2.add_init_script(TRACK_INSTRUMENT_JS)
        open_send_view(page2, base_url)
        page2.locator("#scan-address").click()
        page2.locator("#qr-scanner").wait_for(state="visible", timeout=5000)
        page2.wait_for_function("() => window.__scanTest.tracks.some(t => t.readyState === 'live')", timeout=5000)
        # Simulate video breaking out of its box to fullscreen dimensions
        page2.evaluate("""() => {
          const v = document.querySelector('#qr-video');
          v.getBoundingClientRect = () => ({ width: 390, height: 844, top: 0, left: 0, right: 390, bottom: 844 });
        }""")
        page2.locator("#qr-scanner").wait_for(state="hidden", timeout=5000)
        states2 = page2.evaluate("() => window.__scanTest.tracks.map(t => t.readyState)")
        assert all(s == "ended" for s in states2), f"Size-mismatch takeover did not stop tracks: {states2}"
        page2.close()
        assert_loopback_only(reqs)
        print(f"PASS WebKit W1+W2 (inline attrs + webkitbeginfullscreen & size-mismatch fallback): msg='{fb['msg']}', tracks={fb['states']}")

        # ---- WebKit W3: Real file chooser -> Take photo (screen-photo EXIF-6 JPEG), Choose image, rejections ----
        page3 = ctx.new_page()
        reqs3 = open_send_view(page3, base_url)

        with page3.expect_file_chooser(timeout=5000) as fc:
            page3.locator("#take-qr-photo").click()
        fc.value.set_files(str(alice_screen_jpg))
        page3.wait_for_function(
            "() => document.querySelector('#pq-fp-value').textContent === 'QR8C-46ZE'",
            timeout=15000,
        )
        assert page3.locator("#pq-address").input_value() == ALICE["address"]
        assert any("/vendor/qr/decode.js" in u for u in reqs3), "WebKit should use vendored pure-JS qr@0.7.2"

        # Unreadable photo shows exact plain message and leaves Alice intact
        with page3.expect_file_chooser(timeout=5000) as fc:
            page3.locator("#take-qr-photo").click()
        fc.value.set_files(str(blank_jpg))
        page3.wait_for_function(
            "() => document.querySelector('#pq-msg').textContent.includes('Fill the frame with the code')",
            timeout=15000,
        )
        assert page3.locator("#pq-msg").text_content().strip() == "Could not read the code. Fill the frame with the code and hold steady."
        assert page3.locator("#pq-address").input_value() == ALICE["address"]

        # Choose image -> Bob PNG
        with page3.expect_file_chooser(timeout=5000) as fc:
            page3.locator("#choose-qr-image").click()
        fc.value.set_files(str(bob_png))
        page3.wait_for_function(
            "() => document.querySelector('#pq-fp-value').textContent === 'PRUH-QQ9U'",
            timeout=15000,
        )
        assert page3.locator("#pq-address").input_value() == BOB["address"]

        # Choose image -> Solana Pay rejected cleanly, Bob unchanged
        with page3.expect_file_chooser(timeout=5000) as fc:
            page3.locator("#choose-qr-image").click()
        fc.value.set_files(str(sol_pay_png))
        page3.wait_for_function(
            "() => /Solana Pay/i.test(document.querySelector('#pq-msg').textContent)",
            timeout=10000,
        )
        assert page3.locator("#pq-address").input_value() == BOB["address"]

        assert_loopback_only(reqs3)
        assert_no_address_stored(page3, ALICE["address"], ALICE["fingerprint_grouped"])
        assert_no_address_stored(page3, BOB["address"], BOB["fingerprint_grouped"])
        print("PASS WebKit W3 (Take photo EXIF-6 screen JPEG -> Alice, blank photo msg, Choose image -> Bob, Solana Pay reject)")

        # ---- WebKit W4: Spoofed iPhone WKWebView UA -> Scan address opens photo path directly ----
        ctx4 = browser.new_context(user_agent=IPHONE_WKWEBVIEW_UA)
        page4 = ctx4.new_page()
        page4.add_init_script("window.__scanTestMockStream = true;")
        page4.add_init_script(TRACK_INSTRUMENT_JS)
        reqs4 = open_send_view(page4, base_url)
        assert_inline_video_and_controls(page4)
        assert page4.locator("#scan-hint").is_visible()
        assert page4.locator("#scan-hint").text_content().strip() == EMBEDDED_HINT_TEXT
        assert page4.locator("#scan-address").get_attribute("data-mode") == "photo"

        with page4.expect_file_chooser(timeout=5000) as fc:
            page4.locator("#scan-address").click()
        fc.value.set_files(str(alice_screen_jpg))
        page4.wait_for_function(
            "() => document.querySelector('#pq-fp-value').textContent === 'QR8C-46ZE'",
            timeout=15000,
        )
        assert page4.locator("#pq-address").input_value() == ALICE["address"]
        assert page4.locator("#qr-scanner").is_hidden()
        gum_calls4 = page4.evaluate("() => window.__scanTest.getUserMediaCalls.length")
        assert gum_calls4 == 0, f"WKWebView must not call getUserMedia, got {gum_calls4}"
        assert_loopback_only(reqs4)
        assert_no_address_stored(page4, ALICE["address"], ALICE["fingerprint_grouped"])
        ctx4.close()
        print("PASS WebKit W4 (spoofed iPhone WKWebView UA -> Scan address photo path + hint + Alice decode)")

        # ---- WebKit W5: Normal WebKit UA + 10-second offer on undecodable live feed ----
        ctx5 = browser.new_context()
        page5 = ctx5.new_page()
        page5.add_init_script("window.__scanTestMockStream = true;")
        page5.add_init_script(TRACK_INSTRUMENT_JS)
        reqs5 = open_send_view(page5, base_url)
        assert page5.locator("#scan-hint").is_hidden()
        assert page5.locator("#scan-address").get_attribute("data-mode") == "live"

        page5.locator("#scan-address").click()
        page5.locator("#qr-scanner").wait_for(state="visible", timeout=5000)
        page5.wait_for_function("() => window.__scanTest.tracks.some(t => t.readyState === 'live')", timeout=5000)
        assert page5.locator("#qr-take-photo-offer").is_hidden()

        # Real 10-second timeout -> offer appears inside camera box without closing live view
        page5.locator("#qr-take-photo-offer").wait_for(state="visible", timeout=14000)
        assert page5.locator("#qr-take-photo-offer").text_content().strip() == OFFER_BTN_TEXT
        assert page5.locator("#qr-scanner").is_visible(), "10-second offer must not close live view by itself"
        live_before_click = page5.evaluate("() => window.__scanTest.tracks.some(t => t.readyState === 'live')")
        assert live_before_click is True

        with page5.expect_file_chooser(timeout=5000) as fc:
            page5.locator("#qr-take-photo-offer").click()
        page5.locator("#qr-scanner").wait_for(state="hidden", timeout=5000)
        states5 = page5.evaluate("() => window.__scanTest.tracks.map(t => t.readyState)")
        assert len(states5) >= 1 and all(s == "ended" for s in states5)
        fc.value.set_files(str(alice_screen_jpg))
        page5.wait_for_function(
            "() => document.querySelector('#pq-fp-value').textContent === 'QR8C-46ZE'",
            timeout=15000,
        )
        assert page5.locator("#scan-hint").is_visible()
        assert page5.locator("#scan-address").get_attribute("data-mode") == "photo"
        gum_before = page5.evaluate("() => window.__scanTest.getUserMediaCalls.length")
        with page5.expect_file_chooser(timeout=5000) as fc2:
            page5.locator("#scan-address").click()
        assert fc2.value is not None
        assert page5.evaluate("() => window.__scanTest.getUserMediaCalls.length") == gum_before
        assert_loopback_only(reqs5)
        assert_no_address_stored(page5, ALICE["address"], ALICE["fingerprint_grouped"])

        # Reload resets in-memory choice back to live video
        open_send_view(page5, base_url)
        assert page5.locator("#scan-hint").is_hidden()
        assert page5.locator("#scan-address").get_attribute("data-mode") == "live"
        ctx5.close()
        print("PASS WebKit W5 (10s undecodable live offer -> photo path + in-memory only)")
        return True
    finally:
        browser.close()


def main():
    chrome_exe = find_chromium_executable()
    if not chrome_exe:
        print("FAIL: No Chromium/Chrome executable found", file=sys.stderr)
        sys.exit(1)

    httpd, port = start_server()
    base_url = f"http://127.0.0.1:{port}/?preview=1&speed=40"

    try:
        with tempfile.TemporaryDirectory(prefix="aspis-qr-test-") as tmp:
            tmp_path = pathlib.Path(tmp)
            alice_qr = Image.open(KIT_DIR / ALICE["qr_png"])
            alice_y4m = tmp_path / "alice_1080p.y4m"
            rgb_to_y4m(frame_qr_image(alice_qr, 1920, 1080, 760), alice_y4m)

            alice_screen_jpg = tmp_path / "alice_screen_exif6.jpg"
            make_screen_photo_exif_jpeg(alice_qr, alice_screen_jpg, orientation=6)

            blank_jpg = tmp_path / "blank.jpg"
            make_blank_jpeg(blank_jpg)
            blank_y4m = tmp_path / "blank_720p.y4m"
            rgb_to_y4m(np.full((720, 1280, 3), 36, dtype=np.uint8), blank_y4m)

            sol_pay_png = tmp_path / "solana_pay.png"
            sol_pay_qr = make_qr_png_via_node(
                "solana:9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin?amount=0.1",
                sol_pay_png,
            )
            sol_pay_y4m = tmp_path / "solana_pay.y4m"
            rgb_to_y4m(frame_qr_image(sol_pay_qr, 1280, 720, 560), sol_pay_y4m)

            with sync_playwright() as p:
                second_engines = {
                    name: os.path.exists(getattr(p, name).executable_path)
                    for name in ("webkit", "firefox")
                }
                print(f"ENV chrome={chrome_exe}")
                print(f"ENV second_engines={json.dumps(second_engines)}")

                # ---- Chrome Run 1: Default Chrome with 1920x1080 fake camera feed ----
                browser = launch_chrome(p, chrome_exe, alice_y4m)
                try:
                    ctx = browser.new_context(permissions=["camera"])
                    page = ctx.new_page()
                    page.add_init_script(TRACK_INSTRUMENT_JS)
                    reqs = open_send_view(page, base_url)
                    assert_inline_video_and_controls(page)
                    assert page.locator("#scan-hint").is_hidden()
                    assert page.locator("#scan-address").get_attribute("data-mode") == "live"

                    page.locator("#scan-address").click()
                    page.locator("#qr-scanner").wait_for(state="visible", timeout=5000)
                    page.wait_for_function(
                        "() => document.querySelector('#pq-address').value.length === 2011",
                        timeout=15000,
                    )
                    page.locator("#qr-scanner").wait_for(state="hidden", timeout=5000)

                    filled = page.locator("#pq-address").input_value()
                    fp = page.locator("#pq-fp-value").text_content().strip()
                    diag = page.evaluate("""() => ({
                      calls: window.__scanTest.getUserMediaCalls,
                      states: window.__scanTest.tracks.map(t => t.readyState),
                      hasNativeBD: typeof window.BarcodeDetector === 'function',
                      srcNull: document.querySelector('#qr-video').srcObject === null,
                    })""")
                    assert filled == ALICE["address"]
                    assert fp == ALICE["fingerprint_grouped"]
                    assert diag["calls"][0]["video"]["facingMode"]["ideal"] == "environment"
                    assert diag["calls"][0]["video"]["width"]["ideal"] >= 1920
                    assert diag["calls"][0]["video"]["height"]["ideal"] >= 1080
                    assert len(diag["states"]) >= 1 and all(s == "ended" for s in diag["states"])
                    assert diag["srcNull"] is True
                    assert_loopback_only(reqs)
                    assert_no_address_stored(page, ALICE["address"], ALICE["fingerprint_grouped"])
                    print(f"PASS Chrome Run 1 (default 1080p, nativeBD={diag['hasNativeBD']}): scanned Alice -> fp={fp}, tracks={diag['states']}")
                finally:
                    browser.close()

                # ---- Chrome Run 2: Forced pure-JS fallback + focusMode continuous + torch toggle ----
                browser = launch_chrome(p, chrome_exe, sol_pay_y4m)
                try:
                    ctx = browser.new_context(permissions=["camera"])
                    page = ctx.new_page()
                    page.add_init_script("delete window.BarcodeDetector;")
                    page.add_init_script("window.__scanTestCaps = { focusMode: ['continuous'], torch: true };")
                    page.add_init_script(TRACK_INSTRUMENT_JS)
                    reqs = open_send_view(page, base_url)

                    page.locator("#scan-address").click()
                    page.locator("#qr-scanner").wait_for(state="visible", timeout=5000)
                    page.locator("#qr-torch").wait_for(state="visible", timeout=5000)
                    page.locator("#qr-torch").click()
                    page.wait_for_function(
                        "() => document.querySelector('#qr-torch').getAttribute('aria-pressed') === 'true'",
                        timeout=5000,
                    )
                    page.locator("#qr-close").click()
                    page.locator("#qr-scanner").wait_for(state="hidden", timeout=5000)

                    applied = page.evaluate("() => window.__scanTest.appliedConstraints")
                    assert any(c.get("advanced", [{}])[0].get("focusMode") == "continuous" for c in applied), f"Missing continuous focusMode: {applied}"
                    assert any(c.get("advanced", [{}])[0].get("torch") is True for c in applied), f"Missing torch on: {applied}"
                    assert any(c.get("advanced", [{}])[0].get("torch") is False for c in applied), f"Missing torch off on stop: {applied}"
                    assert page.locator("#qr-torch").is_hidden()
                    print(f"PASS Chrome Run 2a (focusMode continuous + torch toggle/cleanup): applied={applied}")
                finally:
                    browser.close()

                browser = launch_chrome(p, chrome_exe, alice_y4m)
                try:
                    ctx = browser.new_context(permissions=["camera"])
                    page = ctx.new_page()
                    page.add_init_script("delete window.BarcodeDetector;")
                    page.add_init_script(TRACK_INSTRUMENT_JS)
                    reqs = open_send_view(page, base_url)

                    page.locator("#scan-address").click()
                    page.locator("#qr-scanner").wait_for(state="visible", timeout=5000)
                    page.wait_for_function(
                        "() => document.querySelector('#pq-address').value.length === 2011",
                        timeout=15000,
                    )
                    page.locator("#qr-scanner").wait_for(state="hidden", timeout=5000)

                    assert page.locator("#pq-address").input_value() == ALICE["address"]
                    assert page.locator("#pq-fp-value").text_content().strip() == ALICE["fingerprint_grouped"]
                    states = page.evaluate("() => window.__scanTest.tracks.map(t => t.readyState)")
                    assert len(states) >= 1 and all(s == "ended" for s in states)
                    assert any("/vendor/qr/decode.js" in u for u in reqs)
                    assert_loopback_only(reqs)
                    assert_no_address_stored(page, ALICE["address"], ALICE["fingerprint_grouped"])
                    print(f"PASS Chrome Run 2b (vendored pure-JS 1080p fallback): scanned Alice -> fp={ALICE['fingerprint_grouped']}, tracks={states}")
                finally:
                    browser.close()

                # ---- Chrome Run 3: Wrong QR (Solana Pay) + torch hidden when unsupported ----
                browser = launch_chrome(p, chrome_exe, sol_pay_y4m)
                try:
                    ctx = browser.new_context(permissions=["camera"])
                    page = ctx.new_page()
                    page.add_init_script("delete window.BarcodeDetector;")
                    page.add_init_script(TRACK_INSTRUMENT_JS)
                    reqs = open_send_view(page, base_url)

                    page.locator("#scan-address").click()
                    page.locator("#qr-scanner").wait_for(state="visible", timeout=5000)
                    assert page.locator("#qr-torch").is_hidden(), "Torch button must stay hidden when unsupported"
                    page.wait_for_function(
                        "() => /Solana Pay/i.test(document.querySelector('#qr-status').textContent)",
                        timeout=15000,
                    )
                    err_msg = page.locator("#qr-status").text_content().strip()
                    assert page.locator("#pq-address").input_value() == ""
                    assert page.locator("#pq-fingerprint").is_hidden()

                    page.locator("#qr-close").click()
                    page.locator("#qr-scanner").wait_for(state="hidden", timeout=5000)
                    states = page.evaluate("() => window.__scanTest.tracks.map(t => t.readyState)")
                    assert len(states) >= 1 and all(s == "ended" for s in states)
                    assert_loopback_only(reqs)
                    print(f"PASS Chrome Run 3 (wrong QR Solana Pay, torch hidden): msg='{err_msg}', tracks={states}")
                finally:
                    browser.close()

                # ---- Chrome Run 4: Refusal, Take photo (EXIF-6 screen JPEG + blank), Choose image, Paste, takeover, visibilitychange ----
                browser = launch_chrome(p, chrome_exe, sol_pay_y4m)
                try:
                    ctx = browser.new_context(permissions=["camera"])
                    page = ctx.new_page()
                    page.add_init_script("delete window.BarcodeDetector;")
                    page.add_init_script(TRACK_INSTRUMENT_JS)
                    reqs = open_send_view(page, base_url)

                    # 4a. visibilitychange (hidden) stops tracks and keeps live default
                    page.locator("#scan-address").click()
                    page.locator("#qr-scanner").wait_for(state="visible", timeout=5000)
                    page.wait_for_function(
                        "() => window.__scanTest.tracks.some(t => t.readyState === 'live')",
                        timeout=5000,
                    )
                    page.evaluate("""() => {
                      Object.defineProperty(document, 'hidden', { configurable: true, get: () => true });
                      document.dispatchEvent(new Event('visibilitychange'));
                    }""")
                    page.locator("#qr-scanner").wait_for(state="hidden", timeout=5000)
                    states = page.evaluate("() => window.__scanTest.tracks.map(t => t.readyState)")
                    assert len(states) >= 1 and all(s == "ended" for s in states)
                    assert page.locator("#scan-hint").is_hidden(), "visibilitychange must not switch default to photo"
                    page.evaluate("() => { Object.defineProperty(document, 'hidden', { configurable: true, get: () => false }); }")

                    # 4b. Refusal -> plain message AND switches Scan address to photo path in memory
                    page.evaluate("() => { window.__scanTestForceError = 'NotAllowedError'; }")
                    page.locator("#scan-address").click()
                    page.locator("#pq-msg").wait_for(state="visible", timeout=5000)
                    refusal = page.locator("#pq-msg").text_content().strip()
                    assert "Take photo" in refusal and "Choose image" in refusal and "Paste" in refusal
                    assert page.locator("#qr-scanner").is_hidden()
                    assert page.locator("#scan-hint").is_visible()
                    assert page.locator("#scan-hint").text_content().strip() == EMBEDDED_HINT_TEXT
                    gum_after_err = page.evaluate("() => window.__scanTest.getUserMediaCalls.length")
                    with page.expect_file_chooser(timeout=5000) as fc_err:
                        page.locator("#scan-address").click()
                    assert fc_err.value is not None
                    assert page.evaluate("() => window.__scanTest.getUserMediaCalls.length") == gum_after_err

                    # 4c. Take photo with synthetic EXIF-6 screen-photo JPEG -> Alice
                    page.locator("#qr-photo-file").set_input_files(str(alice_screen_jpg))
                    page.wait_for_function(
                        "() => document.querySelector('#pq-fp-value').textContent === 'QR8C-46ZE'",
                        timeout=15000,
                    )
                    assert page.locator("#pq-address").input_value() == ALICE["address"]

                    # 4d. Take photo with blank JPEG -> exact failure message, Alice unchanged
                    page.locator("#qr-photo-file").set_input_files(str(blank_jpg))
                    page.wait_for_function(
                        "() => document.querySelector('#pq-msg').textContent.includes('Fill the frame with the code')",
                        timeout=15000,
                    )
                    assert page.locator("#pq-msg").text_content().strip() == "Could not read the code. Fill the frame with the code and hold steady."
                    assert page.locator("#pq-address").input_value() == ALICE["address"]

                    # 4e. Choose image -> Bob PNG, then Solana Pay rejected leaving Bob unchanged
                    page.locator("#qr-image-file").set_input_files(str(KIT_DIR / BOB["qr_png"]))
                    page.wait_for_function(
                        "() => document.querySelector('#pq-fp-value').textContent === 'PRUH-QQ9U'",
                        timeout=10000,
                    )
                    assert page.locator("#pq-address").input_value() == BOB["address"]

                    page.locator("#qr-image-file").set_input_files(str(sol_pay_png))
                    page.wait_for_function(
                        "() => /Solana Pay/i.test(document.querySelector('#pq-msg').textContent)",
                        timeout=10000,
                    )
                    assert page.locator("#pq-address").input_value() == BOB["address"]

                    # 4f. Paste -> Carol uppercase ASPIS1...
                    page.evaluate(
                        "(txt) => { Object.defineProperty(navigator, 'clipboard', { configurable: true, value: { readText: async () => txt } }); }",
                        CAROL["qr_uppercase"],
                    )
                    page.locator("#paste-pq").click()
                    page.wait_for_function(
                        "() => document.querySelector('#pq-fp-value').textContent === 'WYVM-Z352'",
                        timeout=5000,
                    )
                    assert page.locator("#pq-address").input_value() == CAROL["address"]
                    assert_loopback_only(reqs)
                    assert_no_address_stored(page, CAROL["address"], CAROL["fingerprint_grouped"])
                    print(f"PASS Chrome Run 4 (visibilitychange + refusal self-heal + Take photo EXIF-6/blank + Choose image + Paste): tracks={states}")

                    # ---- Chrome Run 5: Lazy WASM init in preview mode + WASM unavailable fails closed ----
                    ctx5a = browser.new_context()
                    page5a = ctx5a.new_page()
                    reqs5a = []
                    page5a.on("request", lambda r: reqs5a.append(r.url))
                    open_send_view(page5a, base_url)
                    assert not any(u.endswith(".wasm") for u in reqs5a), "WASM must not be fetched before an address check"
                    for vec in (ALICE, BOB, CAROL):
                        page5a.evaluate(
                            "(txt) => { Object.defineProperty(navigator, 'clipboard', { configurable: true, value: { readText: async () => txt } }); }",
                            vec["qr_uppercase"],
                        )
                        page5a.locator("#paste-pq").click()
                        page5a.wait_for_function(
                            "(fp) => document.querySelector('#pq-fp-value').textContent === fp",
                            arg=vec["fingerprint_grouped"],
                            timeout=10000,
                        )
                        assert page5a.locator("#pq-address").input_value() == vec["address"]
                    wasm_reqs = [u for u in reqs5a if u.endswith("demo_solflare_browser_bg.wasm")]
                    assert len(wasm_reqs) == 1, f"Expected single lazy WASM fetch, got {wasm_reqs}"
                    assert_loopback_only(reqs5a)
                    ctx5a.close()

                    ctx5b = browser.new_context()
                    page5b = ctx5b.new_page()
                    page5b.route("**/demo_solflare_browser_bg.wasm", lambda route: route.abort())
                    open_send_view(page5b, base_url)
                    page5b.evaluate(
                        "(txt) => { Object.defineProperty(navigator, 'clipboard', { configurable: true, value: { readText: async () => txt } }); }",
                        ALICE["qr_uppercase"],
                    )
                    page5b.locator("#paste-pq").click()
                    page5b.wait_for_function(
                        "() => /could not start/i.test(document.querySelector('#pq-msg').textContent)",
                        timeout=10000,
                    )
                    assert page5b.locator("#pq-address").input_value() == "", "WASM failure must not fill address field"
                    assert page5b.locator("#pq-fingerprint").is_hidden(), "WASM failure must keep fingerprint hidden"
                    ctx5b.close()
                    print("PASS Chrome Run 5 (lazy WASM init in preview mode + WASM-unavailable fails closed)")

                    # ---- Chrome Run 6: Spoofed embedded-web-view UAs (Android WebView + Solflare iOS) ----
                    for label, spoof_ua in (
                        ("Android WebView", ANDROID_WEBVIEW_UA),
                        ("Solflare iOS", SOLFLARE_IOS_UA),
                    ):
                        ctx6 = browser.new_context(permissions=["camera"], user_agent=spoof_ua)
                        page6 = ctx6.new_page()
                        page6.add_init_script(TRACK_INSTRUMENT_JS)
                        reqs6 = open_send_view(page6, base_url)
                        assert_inline_video_and_controls(page6)
                        assert page6.locator("#scan-hint").is_visible()
                        assert page6.locator("#scan-hint").text_content().strip() == EMBEDDED_HINT_TEXT
                        assert page6.locator("#scan-address").get_attribute("data-mode") == "photo"

                        with page6.expect_file_chooser(timeout=5000) as fc6:
                            page6.locator("#scan-address").click()
                        fc6.value.set_files(str(alice_screen_jpg))
                        page6.wait_for_function(
                            "() => document.querySelector('#pq-fp-value').textContent === 'QR8C-46ZE'",
                            timeout=15000,
                        )
                        assert page6.locator("#pq-address").input_value() == ALICE["address"]
                        assert page6.locator("#qr-scanner").is_hidden()
                        gum6 = page6.evaluate("() => window.__scanTest.getUserMediaCalls.length")
                        assert gum6 == 0, f"{label}: Scan address must not call getUserMedia, got {gum6}"
                        assert_loopback_only(reqs6)
                        assert_no_address_stored(page6, ALICE["address"], ALICE["fingerprint_grouped"])
                        ctx6.close()
                    print("PASS Chrome Run 6 (spoofed Android WebView + Solflare iOS -> Scan address photo path + hint + Alice decode)")
                finally:
                    browser.close()

                # ---- Chrome Run 7: 10-second offer on undecodable fake feed + in-memory switch ----
                browser = launch_chrome(p, chrome_exe, blank_y4m)
                try:
                    ctx7 = browser.new_context(permissions=["camera"])
                    page7 = ctx7.new_page()
                    page7.add_init_script("delete window.BarcodeDetector;")
                    page7.add_init_script(TRACK_INSTRUMENT_JS)
                    reqs7 = open_send_view(page7, base_url)
                    assert page7.locator("#scan-hint").is_hidden()
                    assert page7.locator("#scan-address").get_attribute("data-mode") == "live"

                    page7.locator("#scan-address").click()
                    page7.locator("#qr-scanner").wait_for(state="visible", timeout=5000)
                    page7.wait_for_function(
                        "() => window.__scanTest.tracks.some(t => t.readyState === 'live')",
                        timeout=5000,
                    )
                    assert page7.locator("#qr-take-photo-offer").is_hidden()
                    page7.wait_for_timeout(1200)
                    assert page7.locator("#qr-take-photo-offer").is_hidden(), "Offer must not appear before 10 seconds"

                    # Wait for real 10-second offer; live view must remain open while offer is shown
                    page7.locator("#qr-take-photo-offer").wait_for(state="visible", timeout=14000)
                    assert page7.locator("#qr-take-photo-offer").text_content().strip() == OFFER_BTN_TEXT
                    assert page7.locator("#qr-scanner").is_visible(), "10-second offer must not close live view by itself"
                    assert page7.evaluate("() => window.__scanTest.tracks.some(t => t.readyState === 'live')") is True

                    with page7.expect_file_chooser(timeout=5000) as fc7:
                        page7.locator("#qr-take-photo-offer").click()
                    page7.locator("#qr-scanner").wait_for(state="hidden", timeout=5000)
                    states7 = page7.evaluate("() => window.__scanTest.tracks.map(t => t.readyState)")
                    assert len(states7) >= 1 and all(s == "ended" for s in states7)
                    fc7.value.set_files(str(alice_screen_jpg))
                    page7.wait_for_function(
                        "() => document.querySelector('#pq-fp-value').textContent === 'QR8C-46ZE'",
                        timeout=15000,
                    )
                    assert page7.locator("#pq-address").input_value() == ALICE["address"]
                    assert page7.locator("#scan-hint").is_visible()
                    assert page7.locator("#scan-address").get_attribute("data-mode") == "photo"

                    gum_before7 = page7.evaluate("() => window.__scanTest.getUserMediaCalls.length")
                    with page7.expect_file_chooser(timeout=5000) as fc7b:
                        page7.locator("#scan-address").click()
                    assert fc7b.value is not None
                    assert page7.evaluate("() => window.__scanTest.getUserMediaCalls.length") == gum_before7
                    assert_loopback_only(reqs7)
                    assert_no_address_stored(page7, ALICE["address"], ALICE["fingerprint_grouped"])

                    # Reload resets in-memory choice back to live video
                    open_send_view(page7, base_url)
                    assert page7.locator("#scan-hint").is_hidden()
                    assert page7.locator("#scan-address").get_attribute("data-mode") == "live"
                    ctx7.close()
                    print("PASS Chrome Run 7 (10s undecodable fake feed offer -> photo path + in-memory only)")
                finally:
                    browser.close()

                # ---- Real WebKit Engine Tests (W1, W2, W3) ----
                wk_ran = run_webkit_tests(
                    p, base_url, alice_screen_jpg, KIT_DIR / BOB["qr_png"], sol_pay_png, blank_jpg
                )
                assert wk_ran, "Playwright WebKit did not run!"

        print("ALL CHROME + WEBKIT BROWSER TESTS PASSED")
    finally:
        httpd.shutdown()


if __name__ == "__main__":
    main()
