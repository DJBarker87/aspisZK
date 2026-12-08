# Aspis v2 Post-Quantum Address — Owner Phone Test Checklist

> **TEST DATA ONLY — NEVER SEND REAL FUNDS.**  
> All three sample addresses in this folder are derived from fixed public test seeds (`0xa1×64`, `0xb2×64`, `0xc3×64`).

## Files in This Folder

| File | Description |
|---|---|
| `index.html` | One-page interactive test kit (all 3 QRs, copy buttons, built-in round-trip paste & fingerprint verifier, checkboxes). Open on desktop or phone. |
| `test-1-alice.txt` / `test-1-alice-qr.png` | Test Key 1 (Alice) — `2,011` chars, fingerprint **`QR8C-46ZE`**, QR **v27-L Alphanumeric** (`125×125`) |
| `test-2-bob.txt` / `test-2-bob-qr.png` | Test Key 2 (Bob) — `2,011` chars, fingerprint **`PRUH-QQ9U`**, QR **v27-L Alphanumeric** (`125×125`) |
| `test-3-carol.txt` / `test-3-carol-qr.png` | Test Key 3 (Carol) — `2,011` chars, fingerprint **`WYVM-Z352`**, QR **v27-L Alphanumeric** (`125×125`) |
| `test-addresses.json` | Machine-readable test vectors (lowercase `aspis1...`, uppercase `ASPIS1...`, fingerprints, QR metadata). |

All three QR PNGs were pre-verified on macOS using Apple's `Vision` (`VNDetectBarcodesRequest`) decoder: all 3 decode to the exact 2,011-character uppercase `ASPIS1...` payload.

---

## What to Try on a Real Phone (Before Freezing the Address Format)

### 1. QR Scanning (Distance, Lighting, Speed)
- [ ] **iPhone Camera (native app):** Point at `test-1-alice-qr.png`, `test-2-bob-qr.png`, and `test-3-carol-qr.png` (in `index.html` on your laptop/monitor and on a second phone screen).
  - Does the camera lock on quickly (under ~1–2 seconds)?
  - Does it capture the full 2,011-character `ASPIS1...` text without truncation?
  - Paste the scanned string into the **Paste & Fingerprint Check** box in `index.html`: confirm `VALID` and exact fingerprint (`QR8C-46ZE` / `PRUH-QQ9U` / `WYVM-Z352`).
- [ ] **Solflare scanner:** Open Solflare's in-app QR scanner and scan `test-1-alice-qr.png` (and `test-2-bob-qr.png`, `test-3-carol-qr.png`).
  - Does Solflare's scanner read the QR, or does it ignore non-Solana QR formats? (Expected: Solflare's wallet scanner may reject non-base58 Solana addresses; note whether the camera reads it or ignores it, and test scanning inside Solflare's in-app browser if using the web wallet.)

### 2. Mobile Copy-Paste & App Round-Trips
For at least two of the three test addresses (use the **Copy address (`aspis1…`)** button in `index.html`):
- [ ] **WhatsApp:** Paste into a chat (e.g., Message Yourself), send it, long-press / copy the sent message back, and paste into the `index.html` verifier.
  - Check: No truncation, no accidental link/phone-number splitting, `VALID`, fingerprint matches (`QR8C-46ZE` / `PRUH-QQ9U` / `WYVM-Z352`).
- [ ] **Telegram:** Paste into Saved Messages, send, copy back, and paste into the `index.html` verifier.
  - Check: Full 2,011 characters preserved, `VALID`, fingerprint matches.
- [ ] **Apple Notes:** Paste into a new Note. Try **double-tapping** a word in the address — confirm iOS selects the entire 2,011-character alphanumeric token in one gesture (zero punctuation breaks). Copy back and paste into the `index.html` verifier.
  - Check: `VALID`, fingerprint matches.
- [ ] **Solflare:** Paste into Solflare (in-app browser Aspis receive/send input or note field).
  - Check: Does the field accept all 2,011 characters without silent truncation? Confirm the displayed fingerprint matches (`QR8C-46ZE` / `PRUH-QQ9U` / `WYVM-Z352`).

### 3. Fingerprint Cross-Check
- [ ] Confirm you can read and compare the 8-character fingerprint effortlessly across devices:
  - Test Key 1 (Alice): **`QR8C-46ZE`**
  - Test Key 2 (Bob): **`PRUH-QQ9U`**
  - Test Key 3 (Carol): **`WYVM-Z352`**
- [ ] Sanity-check tamper detection: change **one single character** of a pasted address in the `index.html` verifier and confirm it immediately turns red (`INVALID CHECKSUM`).

---

## 4. Aspis Page QR Scan & Photo Path (Real Phone Check)
- [ ] **Inside the Solflare app:** open Send → Private, confirm the label under **Scan address** says *"Opens your camera to take one photo of the code"*, tap **Scan address** → the phone's camera opens for one photo and fills **`QR8C-46ZE`** (Alice).
- [ ] **In Safari:** open Send → Private, tap **Scan address** → live scanning opens inline, fills **`QR8C-46ZE`**, and closes the camera automatically (if nothing reads for 10 s, *"Not reading? Take a photo instead"* appears).
- [ ] **Other buttons (both):** **Take photo**, **Choose image**, and **Paste** stay visible and work; a Solana Pay QR is rejected without overwriting a valid address.

---

## Owner Result Notes (Fill In After Testing)
- Device & iOS version:
- iPhone Camera QR lock-on feel: Pass / Needs tweak (e.g., higher EC or larger display size)
- Solflare scan / paste behavior:
- WhatsApp / Telegram / Notes round-trip:
- Decision: Freeze `aspis1...` (2,011 chars, QR v27-L Alphanumeric) / Adjust format
