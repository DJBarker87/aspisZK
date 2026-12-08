#!/usr/bin/env python3
"""Synthetic laptop-screen re-photograph QR benchmark for Aspis qr-scan.js.

Renders the 3 kit v27-L QR codes onto a simulated laptop LCD (RGB sub-pixel stripe
grid + pixel matrix), re-photographs them through true 3D perspective up to 20 deg,
rolling-shutter refresh banding, ambient screen glare, optical defocus blur, sensor
noise, and real libjpeg 4:2:0 JPEG compression across:
  - Frame sizes: 1280x720 (live 720p), 1920x1080 (live 1080p), 4032x3024 (12MP still)
  - Fills: 30%, 50%, 70%, 90% of the frame's short side
  - Plus a fine-grained pixels/module sweep (1.5 .. 8.0 px/module)

Calls the production demo-solflare-browser/web/qr-scan.js (decodeLiveFrameRgba and
decodePhotoRgba) + pq-address.js in Node over a local binary pipe (zero npm deps).
"""
import io
import json
import math
import pathlib
import struct
import subprocess
import sys
import time
import numpy as np
from PIL import Image, ImageFilter

REPO = pathlib.Path(__file__).resolve().parents[2]
WEB_DIR = REPO / "demo-solflare-browser" / "web"
KIT_DIR = REPO / "docs" / "pq-notes" / "phone-test"
VECTORS = json.loads((KIT_DIR / "test-addresses.json").read_text())["addresses"]

NODE_WORKER = r"""
import fs from 'node:fs';
import { initSync } from %WASM_JS%;
import { decodeLiveFrameRgba, decodePhotoRgba } from %QR_SCAN%;
import { parsePqAddress } from %PQ_ADDR%;

initSync({ module: fs.readFileSync(%WASM_BG%) });

const stdin = process.stdin;
let chunks = [];
let queued = 0;
let ended = false;
let waiters = [];

function wake() {
  while (waiters.length) waiters.shift()();
}
stdin.on('data', chunk => { chunks.push(chunk); queued += chunk.length; wake(); });
stdin.on('end', () => { ended = true; wake(); });

async function readExact(n) {
  while (queued < n) {
    if (ended) return null;
    await new Promise(r => waiters.push(r));
  }
  const full = chunks.length === 1 ? chunks[0] : Buffer.concat(chunks, queued);
  const out = full.subarray(0, n);
  const rest = full.subarray(n);
  chunks = rest.length ? [rest] : [];
  queued = rest.length;
  return out;
}

while (true) {
  const hdr = await readExact(12);
  if (!hdr) break;
  const mode = hdr.readUInt32LE(0); // 0=live, 1=photo, 2=both
  const w = hdr.readUInt32LE(4);
  const h = hdr.readUInt32LE(8);
  const raw = await readExact(w * h * 4);
  if (!raw) break;
  const rgba = new Uint8ClampedArray(raw.buffer, raw.byteOffset, raw.byteLength);
  const res = {};
  if (mode === 0 || mode === 2) {
    const t0 = performance.now();
    const txt = await decodeLiveFrameRgba(rgba, w, h);
    const p = txt ? await parsePqAddress(txt) : { ok: false };
    res.live_ms = performance.now() - t0;
    res.live_fp = p.ok ? p.fingerprintGrouped : null;
  }
  if (mode === 1 || mode === 2) {
    const t0 = performance.now();
    const txt = await decodePhotoRgba(rgba, w, h);
    const p = txt ? await parsePqAddress(txt) : { ok: false };
    res.photo_ms = performance.now() - t0;
    res.photo_fp = p.ok ? p.fingerprintGrouped : null;
  }
  process.stdout.write(JSON.stringify(res) + '\n');
}
"""


def render_lcd_screen(qr_img, scale=3):
    gray = np.array(qr_img.convert("L"), dtype=np.float32) / 255.0
    screen_side = 466  # ~3.50 laptop LCD pixels per QR module
    im_s = Image.fromarray((gray * 255).astype(np.uint8)).resize(
        (screen_side, screen_side), Image.Resampling.NEAREST
    )
    lum = 0.12 + 0.80 * (np.array(im_s, dtype=np.float32) / 255.0)
    h, w = lum.shape
    sub = np.zeros((h * scale, w * scale, 3), dtype=np.float32)
    row_mask = np.ones(h * scale, dtype=np.float32)
    if scale >= 3:
        row_mask[scale - 1 :: scale] = 0.78
    for c in range(3):
        ch = np.repeat(np.repeat(lum, scale, axis=0), scale, axis=1)
        col_mask = np.full(w * scale, 0.45, dtype=np.float32)
        col_mask[c::scale] = 1.25
        sub[:, :, c] = ch * col_mask[None, :] * row_mask[:, None]

    pad = int(screen_side * scale * 0.25)
    H, W = sub.shape[0] + 2 * pad, sub.shape[1] + 2 * pad
    canvas = np.zeros((H, W, 3), dtype=np.float32)
    rm = np.ones(H, dtype=np.float32)
    if scale >= 3:
        rm[scale - 1 :: scale] = 0.78
    for c in range(3):
        cm = np.full(W, 0.45, dtype=np.float32)
        cm[c::scale] = 1.25
        canvas[:, :, c] = 0.86 * cm[None, :] * rm[:, None]
    canvas[pad : pad + sub.shape[0], pad : pad + sub.shape[1]] = sub
    return np.clip(canvas * 255.0, 0, 255).astype(np.uint8), pad, sub.shape[0]


def perspective_coeffs(dst_pts, src_pts):
    matrix = []
    for (x, y), (u, v) in zip(dst_pts, src_pts):
        matrix.append([x, y, 1, 0, 0, 0, -u * x, -u * y])
        matrix.append([0, 0, 0, x, y, 1, -v * x, -v * y])
    A = np.array(matrix, dtype=np.float64)
    B = np.array([c for pt in src_pts for c in pt], dtype=np.float64)
    return tuple(np.linalg.solve(A, B).tolist())


def project_quad(fw, fh, qr_px, pitch_deg, yaw_deg, roll_deg, dx_frac=0.0, dy_frac=0.0):
    f = fh * 1.15
    half = qr_px / 2.0
    corners = np.array(
        [[-half, -half, 0.0], [half, -half, 0.0], [half, half, 0.0], [-half, half, 0.0]],
        dtype=np.float64,
    )
    rx, ry, rz = math.radians(pitch_deg), math.radians(yaw_deg), math.radians(roll_deg)
    Rx = np.array([[1, 0, 0], [0, math.cos(rx), -math.sin(rx)], [0, math.sin(rx), math.cos(rx)]])
    Ry = np.array([[math.cos(ry), 0, math.sin(ry)], [0, 1, 0], [-math.sin(ry), 0, math.cos(ry)]])
    Rz = np.array([[math.cos(rz), -math.sin(rz), 0], [math.sin(rz), math.cos(rz), 0], [0, 0, 1]])
    R = Rz @ Ry @ Rx
    cx, cy = fw / 2.0 + dx_frac * fw, fh / 2.0 + dy_frac * fh
    pts = []
    for p in corners:
        q = R @ p
        z = f + q[2]
        pts.append((cx + f * (q[0] / z), cy + f * (q[1] / z)))
    return pts


def synthesize_rgba(lcd_rgb, qr_pad, qr_span, fw, fh, fill_pct, cfg, rng):
    short_side = min(fw, fh)
    target_qr_px = short_side * (fill_pct / 100.0)
    src_pts = [
        (qr_pad, qr_pad),
        (qr_pad + qr_span, qr_pad),
        (qr_pad + qr_span, qr_pad + qr_span),
        (qr_pad, qr_pad + qr_span),
    ]
    dst_pts = project_quad(
        fw, fh, target_qr_px, cfg["pitch"], cfg["yaw"], cfg["roll"], cfg.get("dx", 0.0), cfg.get("dy", 0.0)
    )
    warped = Image.fromarray(lcd_rgb).transform(
        (fw, fh),
        Image.Transform.PERSPECTIVE,
        perspective_coeffs(dst_pts, src_pts),
        resample=Image.Resampling.BILINEAR,
        fillcolor=(26, 28, 34),
    )
    arr = np.array(warped, dtype=np.float32)

    y_norm = np.linspace(0.0, 1.0, fh, dtype=np.float32)[:, None, None]
    band = 1.0 - cfg["band_amp"] * (0.5 + 0.5 * np.sin(2.0 * math.pi * (cfg["band_cycles"] * y_norm + cfg["band_phase"])))
    arr *= band

    gx = np.linspace(-1.0, 1.0, fw, dtype=np.float32)[None, :, None]
    gy = np.linspace(-1.0, 1.0, fh, dtype=np.float32)[:, None, None]
    arr *= 1.0 + cfg["grad_x"] * gx + cfg["grad_y"] * gy

    arr = np.clip(arr, 0, 255).astype(np.uint8)
    if cfg["blur"] > 0:
        arr = np.array(Image.fromarray(arr).filter(ImageFilter.GaussianBlur(radius=cfg["blur"])), dtype=np.float32)
    else:
        arr = arr.astype(np.float32)
    if cfg["noise"] > 0:
        arr += rng.normal(0.0, cfg["noise"], arr.shape).astype(np.float32)

    im_final = Image.fromarray(np.clip(arr, 0, 255).astype(np.uint8))
    buf = io.BytesIO()
    im_final.save(buf, format="JPEG", quality=cfg["jpeg_q"], subsampling=2)
    buf.seek(0)
    decoded_jpeg = Image.open(buf).convert("RGBA")
    return np.array(decoded_jpeg, dtype=np.uint8).tobytes(), target_qr_px / 133.0


def main():
    t_start = time.time()
    script = (
        NODE_WORKER
        .replace("%WASM_JS%", json.dumps(str(WEB_DIR / "pkg" / "demo_solflare_browser.js")))
        .replace("%WASM_BG%", json.dumps(str(WEB_DIR / "pkg" / "demo_solflare_browser_bg.wasm")))
        .replace("%QR_SCAN%", json.dumps(str(WEB_DIR / "qr-scan.js")))
        .replace("%PQ_ADDR%", json.dumps(str(WEB_DIR / "pq-address.js")))
    )
    proc = subprocess.Popen(
        ["node", "--experimental-wasm-exnref", "--input-type=module", "-e", script],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=sys.stderr,
    )

    def eval_frame(mode_code, w, h, rgba_bytes):
        proc.stdin.write(struct.pack("<III", mode_code, w, h))
        proc.stdin.write(rgba_bytes)
        proc.stdin.flush()
        line = proc.stdout.readline()
        return json.loads(line.decode("utf-8"))

    lcd_cache = {
        v["slug"]: render_lcd_screen(Image.open(KIT_DIR / v["qr_png"]), scale=3)
        for v in VECTORS
    }

    frame_sizes = [
        ("live_1280", 1280, 720, 0.75, 0),
        ("live_1920", 1920, 1080, 0.90, 0),
        ("photo_12mp", 4032, 3024, 1.20, 1),
    ]
    fills = [30, 50, 70, 90]
    profiles = [
        dict(name="straight_moire", pitch=3.0, yaw=-2.0, roll=2.5, dx=0.02, dy=-0.02, band_amp=0.14, band_cycles=3.5, band_phase=0.2, grad_x=0.06, grad_y=-0.05, blur_mul=0.8, noise=6.0, jpeg_q=78),
        dict(name="angle12_screen", pitch=10.0, yaw=-7.0, roll=-5.0, dx=-0.04, dy=0.03, band_amp=0.18, band_cycles=5.0, band_phase=0.6, grad_x=-0.10, grad_y=0.08, blur_mul=1.0, noise=8.0, jpeg_q=75),
        dict(name="angle20_hard", pitch=16.0, yaw=12.0, roll=6.0, dx=0.03, dy=0.03, band_amp=0.16, band_cycles=4.0, band_phase=0.9, grad_x=0.10, grad_y=0.08, blur_mul=1.1, noise=9.0, jpeg_q=72),
    ]

    rng = np.random.default_rng(20261207)
    print("mode        fill  px/mod   rate         avg_ms  straight  angle12  angle20")
    grand_ok = grand_n = 0

    for mode, fw, fh, base_blur, mode_code in frame_sizes:
        for fill in fills:
            ok = n = 0
            ms_sum = 0.0
            profs = {p["name"]: [0, 0] for p in profiles}
            ppm_val = 0.0
            for v in VECTORS:
                lcd_rgb, pad, span = lcd_cache[v["slug"]]
                for prof in profiles:
                    cfg = dict(prof)
                    cfg["blur"] = base_blur * prof["blur_mul"]
                    if fill >= 85:
                        cfg["dx"] = cfg["dy"] = 0.0
                    rgba_bytes, ppm_val = synthesize_rgba(lcd_rgb, pad, span, fw, fh, fill, cfg, rng)
                    res = eval_frame(mode_code, fw, fh, rgba_bytes)
                    fp = res["photo_fp"] if mode_code == 1 else res["live_fp"]
                    dt = res["photo_ms"] if mode_code == 1 else res["live_ms"]
                    hit = fp == v["fingerprint_grouped"]
                    n += 1
                    ok += int(hit)
                    ms_sum += dt
                    profs[prof["name"]][0] += int(hit)
                    profs[prof["name"]][1] += 1
            grand_ok += ok
            grand_n += n
            p0, p1, p2 = profs["straight_moire"], profs["angle12_screen"], profs["angle20_hard"]
            print(
                f"{mode:<11} {fill:>3}%  {ppm_val:>5.2f}   {ok}/{n} ({100*ok/n:>3.0f}%)   {ms_sum/n:>5.0f}ms     {p0[0]}/{p0[1]}       {p1[0]}/{p1[1]}      {p2[0]}/{p2[1]}"
            )
    print(f"TOTAL: {grand_ok}/{grand_n} ({100*grand_ok/grand_n:.1f}%)")

    print("\npx/mod   live_pipeline   photo_pipeline")
    for ppm_target in [1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 5.0, 6.0, 7.0, 8.0]:
        live_ok = photo_ok = total = 0
        for v in VECTORS:
            lcd_rgb, pad, span = lcd_cache[v["slug"]]
            fw, fh = 1920, 1080
            fill_eq = (ppm_target * 133.0 / fh) * 100.0
            if fill_eq > 94.0:
                fw, fh = 3000, 2000
                fill_eq = (ppm_target * 133.0 / fh) * 100.0
            for prof in profiles[:2]:
                cfg = dict(prof)
                cfg["blur"] = 0.85 * prof["blur_mul"]
                cfg["dx"] = cfg["dy"] = 0.0
                rgba_bytes, _ = synthesize_rgba(lcd_rgb, pad, span, fw, fh, fill_eq, cfg, rng)
                res = eval_frame(2, fw, fh, rgba_bytes)
                total += 1
                live_ok += int(res["live_fp"] == v["fingerprint_grouped"])
                photo_ok += int(res["photo_fp"] == v["fingerprint_grouped"])
        print(
            f"{ppm_target:>5.1f}     {live_ok}/{total} ({100*live_ok/total:>3.0f}%)       {photo_ok}/{total} ({100*photo_ok/total:>3.0f}%)"
        )

    proc.stdin.close()
    proc.wait()
    print(f"\nCompleted in {time.time() - t_start:.1f}s")


if __name__ == "__main__":
    main()
