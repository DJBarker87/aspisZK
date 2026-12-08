# PQ Scan Wallet-App Default & Self-Healing (`gm-pqscan3`) — DONE | Rule (`isEmbeddedWebView`): true iff `/\b(?:Solflare|Phantom)(?:Mobile|App|Wallet)?\b/i`, OR iOS/iPadOS WebKit (`/\b(?:iPhone|iPad|iPod)\b/i` or `/\bMacintosh\b/i` with `maxTouchPoints > 1`, plus `/\bAppleWebKit\//i`) without `/\bSafari\//i` and without `/\b(?:CriOS|FxiOS)\//i`, OR Android (`/\bAndroid\b/i`) with `/;\s*wv\)/i` or `/\bVersion\/\d+(?:\.\d+)*\s+Chrome\b/i` | Files changed: `demo-solflare-browser/web/{qr-scan.js,page.js,index.html,ui.css}`, `demo-solflare-browser/test/{pq-scan.test.mjs,pq-scan-browser.py}`, `docs/pq-notes/phone-test/CHECKLIST.md`, `docs/pq-notes/PQ-SCAN3-RESULT.md` | Tests: Node 9/9 PASS (24 UA vectors), Headless Chrome Runs 1–7 PASS (normal live, spoofed Android WebView + Solflare iOS photo path, real 10 s undecodable offer + in-memory switch), Playwright WebKit 26.0 W1–W5 PASS (spoofed iPhone WKWebView photo path, real 10 s offer + in-memory switch), preview amounts PASS | Unverified on real phones: real Solflare iOS/Android in-app `WKWebView`/WebView `navigator.userAgent`, iOS camera sheet invocation via `#scan-address` click inside Solflare, real Safari live-scan 10 s offer UX

## 1. Environment Default & Self-Healing Behavior
- **Pure detector (`demo-solflare-browser/web/qr-scan.js:19`, `isEmbeddedWebView(userAgent, maxTouchPoints)`):**
  1. Wallet in-app token: `/\b(?:Solflare|Phantom)(?:Mobile|App|Wallet)?\b/i`
  2. iOS / iPadOS `WKWebView`: `(/\b(?:iPhone|iPad|iPod)\b/i || (/\bMacintosh\b/i && touchPoints > 1)) && /\bAppleWebKit\//i && !/\bSafari\//i && !/\b(?:CriOS|FxiOS)\//i` (iPhone Chrome `CriOS` and Firefox `FxiOS` stay on live video).
  3. Android WebView: `/\bAndroid\b/i && (/;\s*wv\)/i || /\bVersion\/\d+(?:\.\d+)*\s+Chrome\b/i)`.
- **Detected web view (`page.js:83–98,171–186`, `index.html:38`, `ui.css:281`):** **Scan address** opens the `#qr-photo-file` (`accept="image/*" capture="environment"`) photo path directly without calling `getUserMedia`. The hint under the button shows `"Opens your camera to take one photo of the code"`. **Take photo**, **Choose image**, and **Paste** remain visible in every environment.
- **Self-healing (`qr-scan.js:10–12,940–995,1161–1177`, `page.js:99–111,177–191`, `index.html:48`, `ui.css:300`):**
  - If live video is open and nothing has decoded after 10 s (`PHOTO_OFFER_TIMEOUT_MS = 10_000`), `"Not reading? Take a photo instead"` appears inside `#qr-scanner` without closing live video.
  - If a live session ends via fullscreen takeover, start/mid-session error (`getUserMedia` reject, `<video>` error, or unexpected track `ended`), or pressing the 10 s offer button, the page remembers **in memory only** (`liveVideoUsable = false`; zero `localStorage`/`sessionStorage` writes; resets on reload) that **Scan address** uses the photo path for the rest of the visit.
  - Normal browsers keep live video as the default with no visual change; normal Close or `visibilitychange` does not switch the default.

## 2. Files Changed (JS / CSS / Tests / Docs Only; No Rust / WASM / Deploy)
- `demo-solflare-browser/web/qr-scan.js`: `isEmbeddedWebView`, `PHOTO_OFFER_TIMEOUT_MS`, `LIVE_ERROR_FALLBACK_MESSAGE`, 10 s `onPhotoOffer` timer, mid-session `video` error / track `ended` fallback.
- `demo-solflare-browser/web/page.js`: environment-aware initial `liveVideoUsable`, `rememberPhotoPath()`, `#scan-hint` sync, `#qr-take-photo-offer` click handler, error-path fallback.
- `demo-solflare-browser/web/index.html`, `demo-solflare-browser/web/ui.css`: `#scan-hint` under action buttons, `#qr-take-photo-offer` inside `#qr-scanner`.
- `demo-solflare-browser/test/pq-scan.test.mjs`: 24-case table-driven unit test for `isEmbeddedWebView`.
- `demo-solflare-browser/test/pq-scan-browser.py`: Chrome Runs 6–7 (spoofed Android WebView + Solflare iOS photo path, real 10 s undecodable feed offer + in-memory reload reset), updated Run 4 (refusal self-heal + `visibilitychange`), WebKit W4–W5 (spoofed iPhone WKWebView photo path, real 10 s offer + reload reset), strict zero-storage check.
- `docs/pq-notes/phone-test/CHECKLIST.md`: §4 condensed to 3 lines for the owner's next phone check.

## 3. Verification Receipts
- `node --experimental-wasm-exnref --test demo-solflare-browser/test/pq-scan.test.mjs` — **9/9 PASS** (3.98 s; 24/24 UA vectors, 48/54 degraded suite, Rust/WASM parity).
- `python3 demo-solflare-browser/test/pq-scan-browser.py` — **ALL PASS**:
  - Headless Chrome: Runs **1, 2a, 2b, 3, 4, 5, 6, 7** PASS (normal UA opens live video; spoofed Android WebView & Solflare iOS open file chooser with `getUserMediaCalls=0` and decode Alice `QR8C-46ZE`; 10 s blank `.y4m` shows offer while live stream stays active, click stops tracks + opens file chooser + switches default in memory only; zero storage writes; loopback-only).
  - Playwright WebKit 26.0 (`/tmp/aspis-pw-webkit`): **W1+W2, W3, W4, W5** PASS (spoofed iPhone WKWebView UA opens file chooser directly and decodes Alice `QR8C-46ZE`; normal UA shows 10 s offer without closing live view and switches in memory only).
- `python3 demo-solflare-browser/test/pq-preview-amount.py` — **PASS**.

## 4. Remains Unverified on Real Phones
- Actual `navigator.userAgent` sent by the Solflare iOS and Android apps' current in-app browsers (if a wallet spoofs a standard Safari/Chrome UA without a wallet token, the 10 s offer / takeover self-healing covers it).
- Physical iPhone/Android camera sheet behavior when `#qr-photo-file.click()` is triggered from `#scan-address` inside Solflare and from the 10 s offer button in Safari.
- Real-device glare/autofocus and Firefox mobile.
