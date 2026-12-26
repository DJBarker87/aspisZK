// Local-only QR code reader for camera streams, system-camera photos, and chosen images.
// Uses native BarcodeDetector when available and falls back to the vendored pure-JS qr@0.7.2 decoder.
// No frame, image, or decoded text ever leaves the page or is written to storage.

export const PHOTO_FAIL_MESSAGE =
  'Could not read the code. Fill the frame with the code and hold steady.';
export const LIVE_GUIDE_MESSAGE = 'Fill the square with the code';
export const FULLSCREEN_FALLBACK_MESSAGE =
  'Live camera opens full screen here. Use Take photo instead.';
export const LIVE_ERROR_FALLBACK_MESSAGE =
  'Live camera stopped. Use Take photo, Choose image, or Paste instead.';
export const PHOTO_OFFER_TIMEOUT_MS = 10_000;

const MAX_LIVE_SIDE = 1920;

let nativePromise = null;
let fallbackPromise = null;

export function isEmbeddedWebView(userAgent, maxTouchPoints) {
  const ua =
    userAgent !== undefined
      ? userAgent
      : typeof navigator !== 'undefined'
        ? navigator.userAgent
        : '';
  const touchPoints =
    maxTouchPoints !== undefined
      ? maxTouchPoints
      : userAgent === undefined && typeof navigator !== 'undefined'
        ? navigator.maxTouchPoints || 0
        : 0;
  if (typeof ua !== 'string' || !ua) return false;
  if (/\b(?:Solflare|Phantom)(?:Mobile|App|Wallet)?\b/i.test(ua)) return true;

  const isIosWebKit =
    (/\b(?:iPhone|iPad|iPod)\b/i.test(ua) ||
      (/\bMacintosh\b/i.test(ua) && touchPoints > 1)) &&
    /\bAppleWebKit\//i.test(ua);
  if (isIosWebKit && !/\bSafari\//i.test(ua) && !/\b(?:CriOS|FxiOS)\//i.test(ua)) {
    return true;
  }

  if (
    /\bAndroid\b/i.test(ua) &&
    (/;\s*wv\)/i.test(ua) || /\bVersion\/\d+(?:\.\d+)*\s+Chrome\b/i.test(ua))
  ) {
    return true;
  }

  return false;
}

export function canUseLiveCamera() {
  return (
    typeof navigator !== 'undefined' &&
    Boolean(navigator.mediaDevices && typeof navigator.mediaDevices.getUserMedia === 'function')
  );
}

async function getNativeDetector() {
  if (nativePromise) return nativePromise;
  nativePromise = (async () => {
    if (typeof globalThis.BarcodeDetector !== 'function') return null;
    try {
      if (typeof globalThis.BarcodeDetector.getSupportedFormats === 'function') {
        const formats = await globalThis.BarcodeDetector.getSupportedFormats();
        if (!Array.isArray(formats) || !formats.includes('qr_code')) return null;
      }
      return new globalThis.BarcodeDetector({ formats: ['qr_code'] });
    } catch {
      return null;
    }
  })();
  return nativePromise;
}

async function getFallbackDecoder() {
  if (!fallbackPromise) {
    fallbackPromise = import('./vendor/qr/decode.js').then(m => m.default || m.decodeQR);
  }
  return fallbackPromise;
}

export async function decodeRgba(data, width, height, opts = {}) {
  const decodeQR = await getFallbackDecoder();
  try {
    const text = decodeQR({ data, width, height }, opts);
    return typeof text === 'string' && text.length > 0 ? text : null;
  } catch {
    return null;
  }
}

async function decodeLuma(luma, width, height, opts = {}) {
  const decodeQR = await getFallbackDecoder();
  try {
    const text = decodeQR({ data: luma, width, height }, { ...opts, format: 'I420' });
    return typeof text === 'string' && text.length > 0 ? text : null;
  } catch {
    return null;
  }
}

// ---- JPEG EXIF orientation & SOF dimension parser (pure JS, no dependencies) ----

export function readJpegHeaderInfo(buffer) {
  const bytes = buffer instanceof Uint8Array ? buffer : new Uint8Array(buffer);
  const info = { orientation: 1, sofWidth: 0, sofHeight: 0 };
  if (bytes.length < 4 || bytes[0] !== 0xff || bytes[1] !== 0xd8) return info;

  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let offset = 2;
  while (offset + 4 <= bytes.length) {
    if (bytes[offset] !== 0xff) break;
    while (offset < bytes.length && bytes[offset] === 0xff) offset++;
    if (offset >= bytes.length) break;
    const marker = bytes[offset++];
    if (marker === 0xd9 || marker === 0xda) break; // EOI / SOS
    if (marker >= 0xd0 && marker <= 0xd8) continue; // standalone markers
    if (offset + 2 > bytes.length) break;
    const segLen = view.getUint16(offset, false);
    if (segLen < 2 || offset + segLen > bytes.length) break;

    // APP1 EXIF segment
    if (
      marker === 0xe1 &&
      segLen >= 16 &&
      bytes[offset + 2] === 0x45 && // E
      bytes[offset + 3] === 0x78 && // x
      bytes[offset + 4] === 0x69 && // i
      bytes[offset + 5] === 0x66 && // f
      bytes[offset + 6] === 0x00 &&
      bytes[offset + 7] === 0x00
    ) {
      const tiffStart = offset + 8;
      if (tiffStart + 8 <= bytes.length) {
        const le = bytes[tiffStart] === 0x49 && bytes[tiffStart + 1] === 0x49; // II
        const be = bytes[tiffStart] === 0x4d && bytes[tiffStart + 1] === 0x4d; // MM
        if ((le || be) && view.getUint16(tiffStart + 2, le) === 42) {
          const ifdOffset = view.getUint32(tiffStart + 4, le);
          const ifdStart = tiffStart + ifdOffset;
          if (ifdStart + 2 <= bytes.length) {
            const entries = view.getUint16(ifdStart, le);
            for (let i = 0; i < entries; i++) {
              const entry = ifdStart + 2 + i * 12;
              if (entry + 12 > bytes.length) break;
              if (view.getUint16(entry, le) === 0x0112) {
                const val = view.getUint16(entry + 8, le);
                if (val >= 1 && val <= 8) info.orientation = val;
                break;
              }
            }
          }
        }
      }
    }

    // SOF0 / SOF1 / SOF2 frame dimensions
    if ((marker === 0xc0 || marker === 0xc1 || marker === 0xc2) && segLen >= 9 && info.sofWidth === 0) {
      info.sofHeight = view.getUint16(offset + 3, false);
      info.sofWidth = view.getUint16(offset + 5, false);
    }

    offset += segLen;
  }
  return info;
}

export function readExifOrientation(buffer) {
  return readJpegHeaderInfo(buffer).orientation;
}

export function applyExifOrientationToRgba(data, width, height, orientation) {
  if (!orientation || orientation === 1) return { data, width, height };
  const swapped = orientation >= 5 && orientation <= 8;
  const outW = swapped ? height : width;
  const outH = swapped ? width : height;
  const out = new Uint8ClampedArray(outW * outH * 4);
  for (let y = 0; y < height; y++) {
    for (let x = 0; x < width; x++) {
      let dx = x;
      let dy = y;
      switch (orientation) {
        case 2: dx = width - 1 - x; dy = y; break;
        case 3: dx = width - 1 - x; dy = height - 1 - y; break;
        case 4: dx = x; dy = height - 1 - y; break;
        case 5: dx = y; dy = x; break;
        case 6: dx = height - 1 - y; dy = x; break;
        case 7: dx = height - 1 - y; dy = width - 1 - x; break;
        case 8: dx = y; dy = width - 1 - x; break;
      }
      const s = (y * width + x) * 4;
      const d = (dy * outW + dx) * 4;
      out[d] = data[s];
      out[d + 1] = data[s + 1];
      out[d + 2] = data[s + 2];
      out[d + 3] = data[s + 3];
    }
  }
  return { data: out, width: outW, height: outH };
}

function applyExifCanvasTransform(ctx, orientation, outW, outH) {
  switch (orientation) {
    case 2: ctx.transform(-1, 0, 0, 1, outW, 0); break;
    case 3: ctx.transform(-1, 0, 0, -1, outW, outH); break;
    case 4: ctx.transform(1, 0, 0, -1, 0, outH); break;
    case 5: ctx.transform(0, 1, 1, 0, 0, 0); break;
    case 6: ctx.transform(0, 1, -1, 0, outW, 0); break;
    case 7: ctx.transform(0, -1, -1, 0, outW, outH); break;
    case 8: ctx.transform(0, -1, 1, 0, 0, outH); break;
  }
}

// ---- Pure-JS luma, moire-blur, local-contrast, adaptive-threshold, resize & crop ----

function rgbaToBalancedLuma(rgba, width, height) {
  // Equal RGB average reduces green-channel dominance on RGB LCD subpixel grids.
  const n = width * height;
  const lum = new Uint8Array(n);
  for (let i = 0, j = 0; i < n; i++, j += 4) {
    lum[i] = ((rgba[j] + rgba[j + 1] + rgba[j + 2]) * 0.33333334 + 0.5) | 0;
  }
  return lum;
}

function moireBlurLuma(lum, width, height, passes = 1) {
  let src = lum;
  const n = width * height;
  const tmp = new Uint8Array(n);
  for (let p = 0; p < passes; p++) {
    const dst = new Uint8Array(n);
    // Horizontal [1, 2, 1] / 4
    for (let y = 0; y < height; y++) {
      const row = y * width;
      tmp[row] = width > 1 ? (src[row] * 3 + src[row + 1] + 2) >> 2 : src[row];
      for (let x = 1; x < width - 1; x++) {
        tmp[row + x] = (src[row + x - 1] + (src[row + x] << 1) + src[row + x + 1] + 2) >> 2;
      }
      if (width > 1) {
        tmp[row + width - 1] = (src[row + width - 2] + src[row + width - 1] * 3 + 2) >> 2;
      }
    }
    // Vertical [1, 2, 1] / 4
    for (let x = 0; x < width; x++) {
      dst[x] = height > 1 ? (tmp[x] * 3 + tmp[x + width] + 2) >> 2 : tmp[x];
    }
    for (let y = 1; y < height - 1; y++) {
      const r0 = (y - 1) * width;
      const r1 = y * width;
      const r2 = (y + 1) * width;
      for (let x = 0; x < width; x++) {
        dst[r1 + x] = (tmp[r0 + x] + (tmp[r1 + x] << 1) + tmp[r2 + x] + 2) >> 2;
      }
    }
    if (height > 1) {
      const r0 = (height - 2) * width;
      const r1 = (height - 1) * width;
      for (let x = 0; x < width; x++) {
        dst[r1 + x] = (tmp[r0 + x] + tmp[r1 + x] * 3 + 2) >> 2;
      }
    }
    src = dst;
  }
  return src;
}

function localContrastLuma(lum, width, height, radius, binary = false) {
  const sw = width + 1;
  const ii = new Float64Array(sw * (height + 1));
  for (let y = 0; y < height; y++) {
    let rowSum = 0;
    const srcOff = y * width;
    const dstOff = (y + 1) * sw;
    const prevOff = y * sw;
    for (let x = 0; x < width; x++) {
      rowSum += lum[srcOff + x];
      ii[dstOff + x + 1] = ii[prevOff + x + 1] + rowSum;
    }
  }
  const out = new Uint8Array(width * height);
  for (let y = 0; y < height; y++) {
    const y0 = y > radius ? y - radius : 0;
    const y1 = y + radius + 1 < height ? y + radius + 1 : height;
    const r0 = y0 * sw;
    const r1 = y1 * sw;
    const rowOff = y * width;
    for (let x = 0; x < width; x++) {
      const x0 = x > radius ? x - radius : 0;
      const x1 = x + radius + 1 < width ? x + radius + 1 : width;
      const mean = (ii[r1 + x1] - ii[r0 + x1] - ii[r1 + x0] + ii[r0 + x0]) / ((y1 - y0) * (x1 - x0));
      const v = lum[rowOff + x];
      if (binary) {
        out[rowOff + x] = v < mean * 0.94 ? 0 : 255;
      } else {
        const s = 128 + (v - mean) * 2.2;
        out[rowOff + x] = s <= 0 ? 0 : s >= 255 ? 255 : s | 0;
      }
    }
  }
  return out;
}

function sharpenLuma(lum, width, height, amount = 0.85) {
  const blurred = moireBlurLuma(lum, width, height, 1);
  const out = new Uint8Array(lum.length);
  for (let i = 0; i < lum.length; i++) {
    const v = lum[i] + (lum[i] - blurred[i]) * amount;
    out[i] = v <= 0 ? 0 : v >= 255 ? 255 : v | 0;
  }
  return out;
}

function resizeRgbaArea(img, maxSide) {
  const { width: sw, height: sh, data: src } = img;
  if (Math.max(sw, sh) <= maxSide) return img;
  const scale = maxSide / Math.max(sw, sh);
  const dw = Math.max(1, Math.round(sw * scale));
  const dh = Math.max(1, Math.round(sh * scale));
  const out = new Uint8ClampedArray(dw * dh * 4);
  const rx = sw / dw;
  const ry = sh / dh;
  for (let y = 0; y < dh; y++) {
    const sy0 = Math.floor(y * ry);
    const sy1 = Math.min(sh, Math.max(sy0 + 1, Math.ceil((y + 1) * ry)));
    for (let x = 0; x < dw; x++) {
      const sx0 = Math.floor(x * rx);
      const sx1 = Math.min(sw, Math.max(sx0 + 1, Math.ceil((x + 1) * rx)));
      let r = 0, g = 0, b = 0, cnt = 0;
      for (let py = sy0; py < sy1; py++) {
        const row = py * sw * 4;
        for (let px = sx0; px < sx1; px++) {
          const o = row + px * 4;
          r += src[o];
          g += src[o + 1];
          b += src[o + 2];
          cnt++;
        }
      }
      const d = (y * dw + x) * 4;
      out[d] = (r / cnt) | 0;
      out[d + 1] = (g / cnt) | 0;
      out[d + 2] = (b / cnt) | 0;
      out[d + 3] = 255;
    }
  }
  return { data: out, width: dw, height: dh };
}

function cropRgba(img, x0, y0, cw, ch) {
  const { width: sw, height: sh, data: src } = img;
  const x = Math.max(0, Math.min(sw - 1, Math.floor(x0)));
  const y = Math.max(0, Math.min(sh - 1, Math.floor(y0)));
  const w = Math.max(1, Math.min(sw - x, Math.floor(cw)));
  const h = Math.max(1, Math.min(sh - y, Math.floor(ch)));
  const out = new Uint8ClampedArray(w * h * 4);
  for (let row = 0; row < h; row++) {
    const sOff = ((y + row) * sw + x) * 4;
    out.set(src.subarray(sOff, sOff + w * 4), row * w * 4);
  }
  return { data: out, width: w, height: h };
}

function nowMs() {
  return typeof performance !== 'undefined' && typeof performance.now === 'function'
    ? performance.now()
    : Date.now();
}

function yieldTick() {
  if (typeof window === 'undefined') return Promise.resolve();
  return new Promise(resolve => setTimeout(resolve, 0));
}

async function tryEnhancedLumaPasses(rgba, width, height, { effort = 10, timeLimit = 180, expired = () => false, fullSet = false } = {}) {
  if (expired()) return null;
  const lum = rgbaToBalancedLuma(rgba, width, height);
  const rad = Math.max(10, Math.round(Math.min(width, height) / 28));

  const blurred = moireBlurLuma(lum, width, height, 1);
  let text = await decodeLuma(blurred, width, height, { effort, timeLimit });
  if (text || expired()) return text;

  if (fullSet) {
    const blurred2 = moireBlurLuma(blurred, width, height, 1);
    text = await decodeLuma(blurred2, width, height, { effort, timeLimit });
    if (text || expired()) return text;
  }

  const lc = localContrastLuma(blurred, width, height, rad, false);
  text = await decodeLuma(lc, width, height, { effort, timeLimit });
  if (text || expired()) return text;

  if (fullSet) {
    const bin = localContrastLuma(blurred, width, height, rad, true);
    text = await decodeLuma(bin, width, height, { effort, timeLimit });
    if (text || expired()) return text;
  }

  return null;
}

/**
 * Multi-pass live-frame decoder (shared by browser live video and Node benchmarks).
 * When passIndex >= 0, executes a single alternating pass so each camera tick stays responsive.
 * When passIndex < 0, runs the complete sequence of live passes (for single-frame testing).
 */
export async function decodeLiveFrameRgba(data, width, height, passIndex = -1) {
  const full = Math.max(width, height) > MAX_LIVE_SIDE ? resizeRgbaArea({ data, width, height }, MAX_LIVE_SIDE) : { data, width, height };
  const s = Math.min(full.width, full.height);
  const sqX = Math.floor((full.width - s) / 2);
  const sqY = Math.floor((full.height - s) / 2);

  let sqCache = null;
  const getSquare = () => {
    if (!sqCache) sqCache = cropRgba(full, sqX, sqY, s, s);
    return sqCache;
  };
  let sqLumCache = null;
  const getSqLum = () => {
    if (!sqLumCache) {
      const sq = getSquare();
      sqLumCache = rgbaToBalancedLuma(sq.data, sq.width, sq.height);
    }
    return sqLumCache;
  };

  async function runOne(idx) {
    const rad = Math.max(10, Math.round(s / 28));
    switch (idx) {
      case 0: {
        // Guide square crop, full sensor resolution
        const sq = getSquare();
        return decodeRgba(sq.data, sq.width, sq.height, { effort: 6, timeLimit: 80 });
      }
      case 1: {
        // Full frame (catches wide / tilted codes whose corners reach past the centre square)
        return decodeRgba(full.data, full.width, full.height, { effort: 12, timeLimit: 180 });
      }
      case 2: {
        // Guide square + moire-reducing blur
        const lum = getSqLum();
        const blurred = moireBlurLuma(lum, s, s, 1);
        return decodeLuma(blurred, s, s, { effort: 8, timeLimit: 110 });
      }
      case 3: {
        // Guide square + local-contrast flat-fielding (cancels refresh banding & screen glare)
        const lum = getSqLum();
        const lc = localContrastLuma(lum, s, s, rad, false);
        return decodeLuma(lc, s, s, { effort: 8, timeLimit: 110 });
      }
      case 4: {
        // Guide square + moire blur + local contrast combo
        const lum = getSqLum();
        const blurred = moireBlurLuma(lum, s, s, 1);
        const lc = localContrastLuma(blurred, s, s, rad, false);
        return decodeLuma(lc, s, s, { effort: 8, timeLimit: 110 });
      }
      case 5: {
        // Guide square + mild unsharp (helps borderline 3.5-4.5 px/module defocus)
        const lum = getSqLum();
        const sharp = sharpenLuma(lum, s, s, 0.85);
        return decodeLuma(sharp, s, s, { effort: 8, timeLimit: 110 });
      }
      case 6: {
        // Guide square + moire blur + adaptive binary threshold
        const lum = getSqLum();
        const blurred = moireBlurLuma(lum, s, s, 1);
        const bin = localContrastLuma(blurred, s, s, rad, true);
        return decodeLuma(bin, s, s, { effort: 8, timeLimit: 110 });
      }
      case 7: {
        // Full frame + moire blur + local contrast (or mild downscale if large)
        const lum = rgbaToBalancedLuma(full.data, full.width, full.height);
        const blurred = moireBlurLuma(lum, full.width, full.height, 1);
        const t = await decodeLuma(blurred, full.width, full.height, { effort: 8, timeLimit: 120 });
        if (t) return t;
        if (s >= 900) {
          const down = resizeRgbaArea(getSquare(), Math.round(s * 0.72));
          return decodeRgba(down.data, down.width, down.height, { effort: 8, timeLimit: 100 });
        }
        return null;
      }
      default:
        return null;
    }
  }

  if (passIndex >= 0) return runOne(passIndex % 8);
  for (let i = 0; i < 8; i++) {
    const text = await runOne(i);
    if (text) return text;
  }
  return null;
}

/**
 * Robust multi-pass still-photo decoder (pure JS RGBA entry point, shared with Node tests).
 * Respects EXIF orientation, tries downscale ladder (2000/1400/1000/3000), centre crops,
 * moire-reducing blur, local contrast / adaptive threshold, and coarse 2x2 overlapping tiles
 * within a bounded time budget.
 */
export async function decodePhotoRgba(
  data,
  width,
  height,
  { orientation = 1, timeBudgetMs = 6000, onProgress = null } = {}
) {
  const deadline = nowMs() + timeBudgetMs;
  const expired = () => nowMs() >= deadline;

  const oriented = applyExifOrientationToRgba(data, width, height, orientation);
  const longSide = Math.max(oriented.width, oriented.height);
  const shortSide = Math.min(oriented.width, oriented.height);

  // Pass 1: Downscale ladder (long side 2000, 1400, 1000, 3000)
  onProgress?.('Reading photo…');
  const scaledCache = new Map();
  for (const ms of [2000, 1400, 1000, 3000]) {
    if (expired()) return null;
    const key = Math.min(ms, longSide);
    if (scaledCache.has(key)) continue;
    const frame = resizeRgbaArea(oriented, key);
    scaledCache.set(key, frame);
    const text = await decodeRgba(frame.data, frame.width, frame.height, { effort: 10, timeLimit: 180 });
    if (text) return text;
    await yieldTick();
  }

  // Pass 2: Centre crops (80% and 55% of short side) for smaller codes in high-res stills
  onProgress?.('Checking centre crop…');
  for (const frac of [0.8, 0.55]) {
    if (expired()) return null;
    const side = Math.round(shortSide * frac);
    const crop = cropRgba(oriented, (oriented.width - side) / 2, (oriented.height - side) / 2, side, side);
    const frame = resizeRgbaArea(crop, 1600);
    let text = await decodeRgba(frame.data, frame.width, frame.height, { effort: 10, timeLimit: 180 });
    if (text) return text;
    text = await tryEnhancedLumaPasses(frame.data, frame.width, frame.height, {
      effort: 10,
      timeLimit: 180,
      expired,
      fullSet: false,
    });
    if (text) return text;
    await yieldTick();
  }

  // Pass 3: Moire-reducing blur + local contrast + adaptive threshold on full frames
  onProgress?.('Reducing screen glare and moiré…');
  for (const key of [1400, 2000]) {
    if (expired()) return null;
    const frame = scaledCache.get(Math.min(key, longSide));
    if (!frame) continue;
    const text = await tryEnhancedLumaPasses(frame.data, frame.width, frame.height, {
      effort: 12,
      timeLimit: 220,
      expired,
      fullSet: true,
    });
    if (text) return text;
    await yieldTick();
  }

  // Pass 4: Coarse 2x2 overlapping tiles (60% x 60% quadrants) for off-centre codes
  onProgress?.('Scanning photo regions…');
  const tw = Math.round(oriented.width * 0.6);
  const th = Math.round(oriented.height * 0.6);
  const tiles = [
    [0, 0],
    [oriented.width - tw, 0],
    [0, oriented.height - th],
    [oriented.width - tw, oriented.height - th],
  ];
  for (const [tx, ty] of tiles) {
    if (expired()) return null;
    const tile = resizeRgbaArea(cropRgba(oriented, tx, ty, tw, th), 1400);
    let text = await decodeRgba(tile.data, tile.width, tile.height, { effort: 8, timeLimit: 160 });
    if (text) return text;
    text = await tryEnhancedLumaPasses(tile.data, tile.width, tile.height, {
      effort: 8,
      timeLimit: 160,
      expired,
      fullSet: false,
    });
    if (text) return text;
    await yieldTick();
  }

  return null;
}

// ---- Canvas helpers for browser video & image files ----

function drawRegionToCanvas(canvas, source, sx, sy, sw, sh, maxSide) {
  let dw = sw;
  let dh = sh;
  if (dw > maxSide || dh > maxSide) {
    const scale = maxSide / Math.max(dw, dh);
    dw = Math.max(1, Math.round(dw * scale));
    dh = Math.max(1, Math.round(dh * scale));
  }
  if (canvas.width !== dw || canvas.height !== dh) {
    canvas.width = dw;
    canvas.height = dh;
  }
  const ctx = canvas.getContext('2d', { willReadFrequently: true });
  ctx.drawImage(source, sx, sy, sw, sh, 0, 0, dw, dh);
  return ctx.getImageData(0, 0, dw, dh);
}

function clearCanvas(canvas) {
  if (!canvas) return;
  canvas.width = 0;
  canvas.height = 0;
}

async function detectNative(detector, source) {
  if (!detector) return null;
  try {
    const hits = await detector.detect(source);
    if (Array.isArray(hits)) {
      for (const hit of hits) {
        if (hit && typeof hit.rawValue === 'string' && hit.rawValue.length > 0) {
          return hit.rawValue;
        }
      }
    }
  } catch {
    // Fall back to pure-JS decoder.
  }
  return null;
}

async function loadImageSource(file) {
  let exif = { orientation: 1, sofWidth: 0, sofHeight: 0 };
  try {
    if (typeof file.slice === 'function') {
      const head = await file.slice(0, 65536).arrayBuffer();
      exif = readJpegHeaderInfo(head);
    }
  } catch {
    // Non-JPEG or unreadable header: keep default orientation 1.
  }

  if (typeof createImageBitmap === 'function') {
    let bmp = null;
    try {
      bmp = await createImageBitmap(file, { imageOrientation: 'from-image' });
    } catch {
      try {
        bmp = await createImageBitmap(file);
      } catch {
        bmp = null;
      }
    }
    if (bmp) {
      let needsOrientation = 1;
      if (exif.orientation >= 5 && exif.sofWidth > 0 && exif.sofHeight > 0 && exif.sofWidth !== exif.sofHeight) {
        // If dimensions were not swapped by createImageBitmap, apply EXIF manually.
        if (bmp.width === exif.sofWidth && bmp.height === exif.sofHeight) {
          needsOrientation = exif.orientation;
        }
      }
      return {
        source: bmp,
        width: bmp.width,
        height: bmp.height,
        orientation: needsOrientation,
        release: () => bmp.close(),
      };
    }
  }

  const url = URL.createObjectURL(file);
  try {
    const img = await new Promise((resolve, reject) => {
      const el = new Image();
      el.onload = () => resolve(el);
      el.onerror = () => reject(new Error('image decode failed'));
      el.src = url;
    });
    const w = img.naturalWidth || img.width;
    const h = img.naturalHeight || img.height;
    let needsOrientation = 1;
    if (exif.orientation >= 5 && exif.sofWidth > 0 && exif.sofHeight > 0 && exif.sofWidth !== exif.sofHeight) {
      if (w === exif.sofWidth && h === exif.sofHeight) {
        needsOrientation = exif.orientation;
      }
    }
    return {
      source: img,
      width: w,
      height: h,
      orientation: needsOrientation,
      release: () => URL.revokeObjectURL(url),
    };
  } catch (err) {
    URL.revokeObjectURL(url);
    throw err;
  }
}

function orientSourceToCanvas(source, width, height, orientation, maxSide = 4096) {
  const swapped = orientation >= 5 && orientation <= 8;
  let outW = swapped ? height : width;
  let outH = swapped ? width : height;
  if (outW > maxSide || outH > maxSide) {
    const scale = maxSide / Math.max(outW, outH);
    outW = Math.max(1, Math.round(outW * scale));
    outH = Math.max(1, Math.round(outH * scale));
  }
  const c = document.createElement('canvas');
  c.width = outW;
  c.height = outH;
  const ctx = c.getContext('2d', { willReadFrequently: true });
  if (orientation > 1) {
    ctx.save();
    applyExifCanvasTransform(ctx, orientation, outW, outH);
    const drawW = swapped ? outH : outW;
    const drawH = swapped ? outW : outH;
    ctx.drawImage(source, 0, 0, drawW, drawH);
    ctx.restore();
  } else {
    ctx.drawImage(source, 0, 0, outW, outH);
  }
  return c;
}

export async function decodeImageFile(file, { onProgress = null, timeBudgetMs = 6000 } = {}) {
  if (!file) return null;
  const deadline = nowMs() + timeBudgetMs;
  const expired = () => nowMs() >= deadline;

  onProgress?.('Reading photo…');
  await yieldTick();

  const loaded = await loadImageSource(file);
  const workCanvas = document.createElement('canvas');
  let orientedCanvas = null;

  try {
    let baseSource = loaded.source;
    let baseW = loaded.width;
    let baseH = loaded.height;

    if (loaded.orientation > 1) {
      orientedCanvas = orientSourceToCanvas(loaded.source, loaded.width, loaded.height, loaded.orientation);
      baseSource = orientedCanvas;
      baseW = orientedCanvas.width;
      baseH = orientedCanvas.height;
    }

    const native = await getNativeDetector();
    const fromNative = await detectNative(native, baseSource);
    if (fromNative) return fromNative;

    const longSide = Math.max(baseW, baseH);
    const shortSide = Math.min(baseW, baseH);

    // Pass 1: Downscale ladder from full resolution (2000, 1400, 1000, 3000)
    onProgress?.('Checking full photo…');
    const triedSizes = new Set();
    const cachedFrames = new Map();
    for (const ms of [2000, 1400, 1000, 3000]) {
      if (expired()) return null;
      const key = Math.min(ms, longSide);
      if (triedSizes.has(key)) continue;
      triedSizes.add(key);
      const frame = drawRegionToCanvas(workCanvas, baseSource, 0, 0, baseW, baseH, key);
      if (ms === 1400 || ms === 2000) cachedFrames.set(key, frame);
      const text = await decodeRgba(frame.data, frame.width, frame.height, { effort: 10, timeLimit: 180 });
      if (text) return text;
      await yieldTick();
    }

    // Pass 2: Centre crops (80% and 55% of short side)
    onProgress?.('Checking centre crop…');
    for (const frac of [0.8, 0.55]) {
      if (expired()) return null;
      const side = Math.round(shortSide * frac);
      const sx = Math.floor((baseW - side) / 2);
      const sy = Math.floor((baseH - side) / 2);
      const frame = drawRegionToCanvas(workCanvas, baseSource, sx, sy, side, side, 1600);
      let text = await decodeRgba(frame.data, frame.width, frame.height, { effort: 10, timeLimit: 180 });
      if (text) return text;
      text = await tryEnhancedLumaPasses(frame.data, frame.width, frame.height, {
        effort: 10,
        timeLimit: 180,
        expired,
        fullSet: false,
      });
      if (text) return text;
      await yieldTick();
    }

    // Pass 3: Moire-reducing blur + local contrast + adaptive threshold on full frames
    onProgress?.('Reducing screen glare and moiré…');
    for (const ms of [1400, 2000]) {
      if (expired()) return null;
      const key = Math.min(ms, longSide);
      const frame = cachedFrames.get(key) || drawRegionToCanvas(workCanvas, baseSource, 0, 0, baseW, baseH, key);
      const text = await tryEnhancedLumaPasses(frame.data, frame.width, frame.height, {
        effort: 12,
        timeLimit: 220,
        expired,
        fullSet: true,
      });
      if (text) return text;
      await yieldTick();
    }

    // Pass 4: Coarse 2x2 overlapping tiles (60% x 60% quadrants)
    onProgress?.('Scanning photo regions…');
    const tw = Math.round(baseW * 0.6);
    const th = Math.round(baseH * 0.6);
    const tiles = [
      [0, 0],
      [baseW - tw, 0],
      [0, baseH - th],
      [baseW - tw, baseH - th],
    ];
    for (const [tx, ty] of tiles) {
      if (expired()) return null;
      const frame = drawRegionToCanvas(workCanvas, baseSource, tx, ty, tw, th, 1400);
      let text = await decodeRgba(frame.data, frame.width, frame.height, { effort: 8, timeLimit: 160 });
      if (text) return text;
      text = await tryEnhancedLumaPasses(frame.data, frame.width, frame.height, {
        effort: 8,
        timeLimit: 160,
        expired,
        fullSet: false,
      });
      if (text) return text;
      await yieldTick();
    }

    return null;
  } finally {
    clearCanvas(workCanvas);
    clearCanvas(orientedCanvas);
    loaded.release();
  }
}

export function cameraErrorMessage(err) {
  const name = err?.name || '';
  if (name === 'NotAllowedError' || name === 'PermissionDeniedError' || name === 'SecurityError') {
    return 'Camera access was refused. Use Take photo, Choose image, or Paste instead.';
  }
  if (name === 'NotFoundError' || name === 'DevicesNotFoundError') {
    return 'No camera was found. Use Take photo, Choose image, or Paste instead.';
  }
  if (name === 'NotReadableError' || name === 'TrackStartError') {
    return 'Camera is busy in another app. Use Take photo, Choose image, or Paste instead.';
  }
  if (name === 'UnsupportedCameraError') {
    return 'Live camera is unavailable here. Use Take photo, Choose image, or Paste instead.';
  }
  return 'Could not start the camera. Use Take photo, Choose image, or Paste instead.';
}

function prepareVideoInlineAttributes(video) {
  video.setAttribute('playsinline', '');
  video.setAttribute('webkit-playsinline', '');
  video.setAttribute('muted', '');
  video.setAttribute('autoplay', '');
  video.setAttribute('disablepictureinpicture', '');
  video.setAttribute('disableremoteplayback', '');
  video.removeAttribute('controls');
  video.controls = false;
  video.playsInline = true;
  video.muted = true;
  video.autoplay = true;
  try { video.disablePictureInPicture = true; } catch {}
  try { video.disableRemotePlayback = true; } catch {}
}

export function isVideoFullscreenTakeover(video) {
  if (!video) return false;
  if (video.webkitDisplayingFullscreen === true) return true;
  if (typeof document !== 'undefined') {
    if (document.fullscreenElement === video || document.webkitFullscreenElement === video) {
      return true;
    }
  }
  const box = video.parentElement;
  if (box && typeof video.getBoundingClientRect === 'function' && typeof box.getBoundingClientRect === 'function') {
    const vRect = video.getBoundingClientRect();
    const bRect = box.getBoundingClientRect();
    if (vRect.width > 20 && vRect.height > 20 && bRect.width > 20 && bRect.height > 20) {
      const tolW = Math.max(24, bRect.width * 0.25);
      const tolH = Math.max(24, bRect.height * 0.25);
      if (Math.abs(vRect.width - bRect.width) > tolW || Math.abs(vRect.height - bRect.height) > tolH) {
        return true;
      }
    }
  }
  return false;
}

async function acquireCameraStream() {
  const attempts = [
    {
      video: {
        facingMode: { ideal: 'environment' },
        width: { ideal: 1920 },
        height: { ideal: 1080 },
      },
      audio: false,
    },
    {
      video: {
        facingMode: { ideal: 'environment' },
        width: { ideal: 1280 },
        height: { ideal: 720 },
      },
      audio: false,
    },
    { video: { facingMode: { ideal: 'environment' } }, audio: false },
    { video: true, audio: false },
  ];

  let lastErr = null;
  for (const constraints of attempts) {
    try {
      return await navigator.mediaDevices.getUserMedia(constraints);
    } catch (err) {
      lastErr = err;
      const name = err?.name || '';
      if (name === 'OverconstrainedError' || name === 'TypeError' || name === 'ConstraintNotSatisfiedError') {
        continue;
      }
      throw err;
    }
  }
  throw lastErr;
}

export function createScanner({
  video,
  onText,
  onStatus,
  onClose,
  onFallback,
  onTorchChange,
  onPhotoOffer,
  offerTimeoutMs = PHOTO_OFFER_TIMEOUT_MS,
}) {
  let stream = null;
  let videoTrack = null;
  let timer = null;
  let offerTimer = null;
  let active = false;
  let canvas = null;
  let tickIndex = 0;
  let torchSupported = false;
  let torchOn = false;
  let fallbackFired = false;
  let offerShown = false;

  function clearOfferTimer() {
    if (offerTimer !== null) {
      clearTimeout(offerTimer);
      offerTimer = null;
    }
  }

  function handleLiveError() {
    if (!active || fallbackFired) return;
    fallbackFired = true;
    stop();
    if (onFallback) onFallback(LIVE_ERROR_FALLBACK_MESSAGE);
  }

  function stop() {
    const wasActive = active || stream !== null;
    active = false;
    if (timer !== null) {
      clearTimeout(timer);
      timer = null;
    }
    clearOfferTimer();
    offerShown = false;
    if (onPhotoOffer) onPhotoOffer(false);
    if (videoTrack && typeof videoTrack.removeEventListener === 'function') {
      try { videoTrack.removeEventListener('ended', handleLiveError); } catch {}
    }
    if (videoTrack && torchOn) {
      try {
        void videoTrack.applyConstraints({ advanced: [{ torch: false }] });
      } catch {}
    }
    torchOn = false;
    torchSupported = false;
    if (onTorchChange) onTorchChange(false, false);

    if (stream) {
      for (const track of stream.getTracks()) {
        try { track.stop(); } catch {}
      }
      stream = null;
    }
    videoTrack = null;
    if (video) {
      try { video.pause(); } catch {}
      video.srcObject = null;
    }
    clearCanvas(canvas);
    canvas = null;
    if (wasActive && onClose) onClose();
  }

  function handleFullscreenTakeover() {
    if (!active || fallbackFired) return;
    fallbackFired = true;
    try { video?.webkitExitFullscreen?.(); } catch {}
    try {
      if (typeof document !== 'undefined' && document.fullscreenElement === video) {
        void document.exitFullscreen?.();
      }
    } catch {}
    stop();
    if (onFallback) onFallback(FULLSCREEN_FALLBACK_MESSAGE);
  }

  function onVisibility() {
    if (document.hidden) stop();
  }

  function onDocFullscreenChange() {
    if (active && isVideoFullscreenTakeover(video)) {
      handleFullscreenTakeover();
    }
  }

  if (typeof document !== 'undefined') {
    document.addEventListener('visibilitychange', onVisibility);
    document.addEventListener('fullscreenchange', onDocFullscreenChange);
    document.addEventListener('webkitfullscreenchange', onDocFullscreenChange);
  }
  if (typeof window !== 'undefined') {
    window.addEventListener('pagehide', stop);
  }
  if (video) {
    video.addEventListener('webkitbeginfullscreen', handleFullscreenTakeover);
    video.addEventListener('error', handleLiveError);
  }

  async function toggleTorch() {
    if (!active || !videoTrack || !torchSupported) return false;
    const next = !torchOn;
    try {
      await videoTrack.applyConstraints({ advanced: [{ torch: next }] });
      torchOn = next;
      if (onTorchChange) onTorchChange(true, torchOn);
      return torchOn;
    } catch {
      torchOn = false;
      torchSupported = false;
      if (onTorchChange) onTorchChange(false, false);
      return false;
    }
  }

  async function scanLoop(native) {
    if (!active || !stream || !video) return;
    if (isVideoFullscreenTakeover(video)) {
      handleFullscreenTakeover();
      return;
    }
    if (video.readyState >= 2 && video.videoWidth > 0 && video.videoHeight > 0) {
      let text = null;
      if (native) {
        text = await detectNative(native, video);
      }
      if (!active) return;
      if (!text) {
        if (!canvas) canvas = document.createElement('canvas');
        const vw = video.videoWidth;
        const vh = video.videoHeight;
        const pass = tickIndex % 8;
        tickIndex++;
        const useFull = pass === 1 || pass === 7;
        if (useFull) {
          const frame = drawRegionToCanvas(canvas, video, 0, 0, vw, vh, MAX_LIVE_SIDE);
          if (pass === 1) {
            text = await decodeRgba(frame.data, frame.width, frame.height, { effort: 12, timeLimit: 140 });
          } else {
            const lum = rgbaToBalancedLuma(frame.data, frame.width, frame.height);
            const blurred = moireBlurLuma(lum, frame.width, frame.height, 1);
            text = await decodeLuma(blurred, frame.width, frame.height, { effort: 8, timeLimit: 110 });
          }
        } else {
          // Crop directly to the on-screen centre guide square at full sensor resolution.
          const s = Math.min(vw, vh);
          const sx = Math.floor((vw - s) / 2);
          const sy = Math.floor((vh - s) / 2);
          const frame = drawRegionToCanvas(canvas, video, sx, sy, s, s, MAX_LIVE_SIDE);
          const rad = Math.max(10, Math.round(frame.width / 28));
          if (pass === 0) {
            text = await decodeRgba(frame.data, frame.width, frame.height, { effort: 6, timeLimit: 80 });
          } else {
            const lum = rgbaToBalancedLuma(frame.data, frame.width, frame.height);
            if (pass === 2) {
              text = await decodeLuma(moireBlurLuma(lum, frame.width, frame.height, 1), frame.width, frame.height, { effort: 8, timeLimit: 110 });
            } else if (pass === 3) {
              text = await decodeLuma(localContrastLuma(lum, frame.width, frame.height, rad, false), frame.width, frame.height, { effort: 8, timeLimit: 110 });
            } else if (pass === 4) {
              const b = moireBlurLuma(lum, frame.width, frame.height, 1);
              text = await decodeLuma(localContrastLuma(b, frame.width, frame.height, rad, false), frame.width, frame.height, { effort: 8, timeLimit: 110 });
            } else if (pass === 5) {
              text = await decodeLuma(sharpenLuma(lum, frame.width, frame.height, 0.85), frame.width, frame.height, { effort: 8, timeLimit: 110 });
            } else if (pass === 6) {
              const b = moireBlurLuma(lum, frame.width, frame.height, 1);
              text = await decodeLuma(localContrastLuma(b, frame.width, frame.height, rad, true), frame.width, frame.height, { effort: 8, timeLimit: 110 });
            }
          }
        }
      }
      if (!active) return;
      if (isVideoFullscreenTakeover(video)) {
        handleFullscreenTakeover();
        return;
      }
      if (text) {
        const accepted = onText ? await onText(text) : true;
        if (!active) return;
        if (accepted) {
          stop();
          return;
        }
      }
    }
    if (active) {
      timer = setTimeout(() => { void scanLoop(native); }, 110);
    }
  }

  async function start() {
    stop();
    if (!canUseLiveCamera()) {
      const err = new Error('Camera unavailable');
      err.name = 'UnsupportedCameraError';
      throw err;
    }

    // Set inline playback attributes BEFORE acquiring/attaching the stream.
    prepareVideoInlineAttributes(video);

    const acquired = await acquireCameraStream();

    // If the page became hidden while awaiting permission, release tracks immediately.
    if (typeof document !== 'undefined' && document.hidden) {
      for (const t of acquired.getTracks()) {
        try { t.stop(); } catch {}
      }
      return false;
    }

    stream = acquired;
    videoTrack = stream.getVideoTracks()[0] || null;
    if (videoTrack && typeof videoTrack.addEventListener === 'function') {
      videoTrack.addEventListener('ended', handleLiveError);
    }
    active = true;
    tickIndex = 0;
    fallbackFired = false;
    offerShown = false;
    if (onPhotoOffer) onPhotoOffer(false);
    if (offerTimeoutMs > 0) {
      offerTimer = setTimeout(() => {
        if (!active || offerShown) return;
        offerShown = true;
        if (onPhotoOffer) onPhotoOffer(true);
      }, offerTimeoutMs);
    }

    // Guarded continuous focus & torch capability detection.
    if (videoTrack && typeof videoTrack.getCapabilities === 'function') {
      try {
        const caps = videoTrack.getCapabilities();
        if (
          caps &&
          Array.isArray(caps.focusMode) &&
          caps.focusMode.includes('continuous') &&
          typeof videoTrack.applyConstraints === 'function'
        ) {
          try {
            await videoTrack.applyConstraints({ advanced: [{ focusMode: 'continuous' }] });
          } catch {}
        }
        torchSupported = Boolean(caps && caps.torch === true && typeof videoTrack.applyConstraints === 'function');
      } catch {
        torchSupported = false;
      }
    }
    if (onTorchChange) onTorchChange(torchSupported, false);

    prepareVideoInlineAttributes(video);
    video.srcObject = stream;
    try {
      await video.play();
    } catch {
      // Some environments start playback on metadata load; loop waits for readyState >= 2.
    }

    if (!active) return false;
    if (isVideoFullscreenTakeover(video)) {
      handleFullscreenTakeover();
      return false;
    }

    if (onStatus) onStatus(LIVE_GUIDE_MESSAGE);

    const native = await getNativeDetector();
    if (!native) {
      await getFallbackDecoder();
    }
    if (!active) return false;
    if (isVideoFullscreenTakeover(video)) {
      handleFullscreenTakeover();
      return false;
    }
    timer = setTimeout(() => { void scanLoop(native); }, 80);
    return true;
  }

  return {
    start,
    stop,
    toggleTorch,
    isActive: () => active,
    hasTorch: () => torchSupported,
    destroy: () => {
      stop();
      if (typeof document !== 'undefined') {
        document.removeEventListener('visibilitychange', onVisibility);
        document.removeEventListener('fullscreenchange', onDocFullscreenChange);
        document.removeEventListener('webkitfullscreenchange', onDocFullscreenChange);
      }
      if (typeof window !== 'undefined') window.removeEventListener('pagehide', stop);
      if (video) {
        video.removeEventListener('webkitbeginfullscreen', handleFullscreenTakeover);
        video.removeEventListener('error', handleLiveError);
      }
    },
  };
}
