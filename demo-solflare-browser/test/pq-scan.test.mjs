import test from 'node:test';
import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';
import { fileURLToPath } from 'node:url';

import { parsePqAddress } from '../web/pq-address.js';
import {
  decodeRgba,
  decodeLiveFrameRgba,
  decodePhotoRgba,
  isEmbeddedWebView,
  readExifOrientation,
  readJpegHeaderInfo,
  applyExifOrientationToRgba,
} from '../web/qr-scan.js';
import encodeQR from '../web/vendor/qr/index.js';
import { initSync, bridge_hash, flow_identity_from_seed, pq_address_inspect } from '../web/pkg/demo_solflare_browser.js';

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = path.resolve(__dirname, '../..');
const KIT_DIR = path.join(REPO_ROOT, 'docs/pq-notes/phone-test');
const WASM_PATH = path.join(REPO_ROOT, 'demo-solflare-browser/web/pkg/demo_solflare_browser_bg.wasm');

initSync({ module: fs.readFileSync(WASM_PATH) });

const TEST_VECTORS = JSON.parse(fs.readFileSync(path.join(KIT_DIR, 'test-addresses.json'), 'utf8')).addresses;

// ---- Minimal PNG decoder (supports 1-bit grayscale and 8-bit Gray/RGB/RGBA) ----
function decodePngRgba(buf) {
  let pos = 8, width = 0, height = 0, bitDepth = 0, colorType = 0;
  const idat = [];
  while (pos < buf.length) {
    const len = buf.readUInt32BE(pos);
    const type = buf.subarray(pos + 4, pos + 8).toString('ascii');
    const data = buf.subarray(pos + 8, pos + 8 + len);
    pos += 12 + len;
    if (type === 'IHDR') {
      width = data.readUInt32BE(0);
      height = data.readUInt32BE(4);
      bitDepth = data[8];
      colorType = data[9];
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      break;
    }
  }
  const raw = zlib.inflateSync(Buffer.concat(idat));
  const rgba = new Uint8ClampedArray(width * height * 4);

  if (bitDepth === 1 && colorType === 0) {
    const rowBytes = Math.ceil(width / 8);
    const recon = new Uint8Array(height * rowBytes);
    for (let y = 0; y < height; y++) {
      const f = raw[y * (rowBytes + 1)];
      const src = y * (rowBytes + 1) + 1;
      const dst = y * rowBytes;
      for (let x = 0; x < rowBytes; x++) {
        const v = raw[src + x];
        const a = x > 0 ? recon[dst + x - 1] : 0;
        const b = y > 0 ? recon[dst - rowBytes + x] : 0;
        recon[dst + x] = (f === 0 ? v : f === 1 ? v + a : f === 2 ? v + b : v) & 0xff;
      }
      for (let x = 0; x < width; x++) {
        const bit = (recon[dst + (x >> 3)] >> (7 - (x & 7))) & 1;
        const g = bit ? 255 : 0;
        const o = (y * width + x) * 4;
        rgba[o] = g; rgba[o + 1] = g; rgba[o + 2] = g; rgba[o + 3] = 255;
      }
    }
    return { data: rgba, width, height };
  }

  const bpp = colorType === 6 ? 4 : colorType === 2 ? 3 : 1;
  const stride = width * bpp;
  const recon = new Uint8Array(height * stride);
  const paeth = (a, b, c) => {
    const p = a + b - c;
    const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
    return pa <= pb && pa <= pc ? a : pb <= pc ? b : c;
  };
  for (let y = 0; y < height; y++) {
    const f = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const dst = y * stride;
    for (let x = 0; x < stride; x++) {
      const v = raw[src + x];
      const a = x >= bpp ? recon[dst + x - bpp] : 0;
      const b = y > 0 ? recon[dst - stride + x] : 0;
      const c = (x >= bpp && y > 0) ? recon[dst - stride + x - bpp] : 0;
      recon[dst + x] = (f === 1 ? v + a : f === 2 ? v + b : f === 3 ? v + ((a + b) >> 1) : f === 4 ? v + paeth(a, b, c) : v) & 0xff;
    }
  }
  for (let i = 0, j = 0; i < width * height; i++) {
    if (bpp === 4) {
      rgba[i * 4] = recon[j++]; rgba[i * 4 + 1] = recon[j++]; rgba[i * 4 + 2] = recon[j++]; rgba[i * 4 + 3] = recon[j++];
    } else if (bpp === 3) {
      rgba[i * 4] = recon[j++]; rgba[i * 4 + 1] = recon[j++]; rgba[i * 4 + 2] = recon[j++]; rgba[i * 4 + 3] = 255;
    } else {
      const g = recon[j++];
      rgba[i * 4] = g; rgba[i * 4 + 1] = g; rgba[i * 4 + 2] = g; rgba[i * 4 + 3] = 255;
    }
  }
  return { data: rgba, width, height };
}

// ---- Pure-JS deterministic image degradations for phone-photo testing ----
function sampleBilinear(img, x, y, bg = 40) {
  const { data, width, height } = img;
  if (x < 0 || y < 0 || x >= width - 1 || y >= height - 1) return bg;
  const x0 = Math.floor(x), y0 = Math.floor(y);
  const fx = x - x0, fy = y - y0;
  const i00 = (y0 * width + x0) * 4;
  const i10 = i00 + 4;
  const i01 = i00 + width * 4;
  const i11 = i01 + 4;
  const top = data[i00] * (1 - fx) + data[i10] * fx;
  const bot = data[i01] * (1 - fx) + data[i11] * fx;
  return top * (1 - fy) + bot * fy;
}

function makeGrayRgba(width, height, fill = 40) {
  const data = new Uint8ClampedArray(width * height * 4);
  for (let i = 0; i < data.length; i += 4) {
    data[i] = fill; data[i + 1] = fill; data[i + 2] = fill; data[i + 3] = 255;
  }
  return { data, width, height };
}

function placeScaled(qr, fw, fh, size, bg = 40) {
  const out = makeGrayRgba(fw, fh, bg);
  const x0 = Math.floor((fw - size) / 2);
  const y0 = Math.floor((fh - size) / 2);
  const sx = qr.width / size;
  const sy = qr.height / size;
  for (let y = 0; y < size; y++) {
    const srcY0 = y * sy, srcY1 = Math.min(qr.height, (y + 1) * sy);
    const iy0 = Math.floor(srcY0), iy1 = Math.max(iy0 + 1, Math.ceil(srcY1));
    for (let x = 0; x < size; x++) {
      const srcX0 = x * sx, srcX1 = Math.min(qr.width, (x + 1) * sx);
      const ix0 = Math.floor(srcX0), ix1 = Math.max(ix0 + 1, Math.ceil(srcX1));
      let sum = 0, cnt = 0;
      for (let py = iy0; py < iy1; py++) {
        for (let px = ix0; px < ix1; px++) {
          sum += qr.data[(py * qr.width + px) * 4];
          cnt++;
        }
      }
      const g = Math.round(sum / cnt);
      const o = ((y0 + y) * fw + (x0 + x)) * 4;
      out.data[o] = g; out.data[o + 1] = g; out.data[o + 2] = g; out.data[o + 3] = 255;
    }
  }
  return out;
}

function gaussianBlur(img, sigma) {
  const radius = Math.max(1, Math.ceil(sigma * 3));
  const kernel = new Float32Array(radius * 2 + 1);
  let norm = 0;
  for (let i = -radius; i <= radius; i++) {
    const v = Math.exp(-(i * i) / (2 * sigma * sigma));
    kernel[i + radius] = v;
    norm += v;
  }
  for (let i = 0; i < kernel.length; i++) kernel[i] /= norm;

  const { width, height, data } = img;
  const tmp = new Float32Array(width * height);
  for (let y = 0; y < height; y++) {
    for (let x = 0; x < width; x++) {
      let acc = 0;
      for (let k = -radius; k <= radius; k++) {
        const px = Math.min(width - 1, Math.max(0, x + k));
        acc += data[(y * width + px) * 4] * kernel[k + radius];
      }
      tmp[y * width + x] = acc;
    }
  }
  const out = new Uint8ClampedArray(width * height * 4);
  for (let y = 0; y < height; y++) {
    for (let x = 0; x < width; x++) {
      let acc = 0;
      for (let k = -radius; k <= radius; k++) {
        const py = Math.min(height - 1, Math.max(0, y + k));
        acc += tmp[py * width + x] * kernel[k + radius];
      }
      const g = Math.max(0, Math.min(255, Math.round(acc)));
      const o = (y * width + x) * 4;
      out[o] = g; out[o + 1] = g; out[o + 2] = g; out[o + 3] = 255;
    }
  }
  return { data: out, width, height };
}

function rotateImage(img, deg, bg = 40) {
  const { width, height } = img;
  const out = makeGrayRgba(width, height, bg);
  const rad = (-deg * Math.PI) / 180;
  const c = Math.cos(rad), s = Math.sin(rad);
  const cx = width / 2, cy = height / 2;
  for (let y = 0; y < height; y++) {
    const dy = y - cy;
    for (let x = 0; x < width; x++) {
      const dx = x - cx;
      const sx = c * dx - s * dy + cx;
      const sy = s * dx + c * dy + cy;
      const g = Math.round(sampleBilinear(img, sx, sy, bg));
      const o = (y * width + x) * 4;
      out.data[o] = g; out.data[o + 1] = g; out.data[o + 2] = g; out.data[o + 3] = 255;
    }
  }
  return out;
}

// Solve 8x8 linear system for inverse homography dst -> src
function solveHomography(dstPts, srcPts) {
  const A = Array.from({ length: 8 }, () => new Float64Array(9));
  for (let i = 0; i < 4; i++) {
    const [x, y] = dstPts[i];
    const [u, v] = srcPts[i];
    const r0 = A[i * 2], r1 = A[i * 2 + 1];
    r0[0] = x; r0[1] = y; r0[2] = 1; r0[6] = -u * x; r0[7] = -u * y; r0[8] = u;
    r1[3] = x; r1[4] = y; r1[5] = 1; r1[6] = -v * x; r1[7] = -v * y; r1[8] = v;
  }
  for (let col = 0; col < 8; col++) {
    let pivot = col;
    for (let r = col + 1; r < 8; r++) {
      if (Math.abs(A[r][col]) > Math.abs(A[pivot][col])) pivot = r;
    }
    [A[col], A[pivot]] = [A[pivot], A[col]];
    const div = A[col][col];
    for (let j = col; j <= 8; j++) A[col][j] /= div;
    for (let r = 0; r < 8; r++) {
      if (r === col) continue;
      const f = A[r][col];
      for (let j = col; j <= 8; j++) A[r][j] -= f * A[col][j];
    }
  }
  return [A[0][8], A[1][8], A[2][8], A[3][8], A[4][8], A[5][8], A[6][8], A[7][8], 1];
}

function perspectiveWarp(qr, fw, fh, size, offsets, bg = 40) {
  const x0 = (fw - size) / 2, y0 = (fh - size) / 2;
  const dst = [
    [x0 + offsets[0][0] * size, y0 + offsets[0][1] * size],
    [x0 + size + offsets[1][0] * size, y0 + offsets[1][1] * size],
    [x0 + size + offsets[2][0] * size, y0 + size + offsets[2][1] * size],
    [x0 + offsets[3][0] * size, y0 + size + offsets[3][1] * size],
  ];
  const src = [[0, 0], [qr.width - 1, 0], [qr.width - 1, qr.height - 1], [0, qr.height - 1]];
  const H = solveHomography(dst, src);
  const out = makeGrayRgba(fw, fh, bg);
  for (let y = 0; y < fh; y++) {
    for (let x = 0; x < fw; x++) {
      const denom = H[6] * x + H[7] * y + H[8];
      const u = (H[0] * x + H[1] * y + H[2]) / denom;
      const v = (H[3] * x + H[4] * y + H[5]) / denom;
      const g = Math.round(sampleBilinear(qr, u, v, bg));
      const o = (y * fw + x) * 4;
      out.data[o] = g; out.data[o + 1] = g; out.data[o + 2] = g; out.data[o + 3] = 255;
    }
  }
  return out;
}

function unevenLight(img, mode) {
  const { width, height, data } = img;
  const out = new Uint8ClampedArray(data.length);
  for (let y = 0; y < height; y++) {
    for (let x = 0; x < width; x++) {
      const o = (y * width + x) * 4;
      let v = data[o];
      if (mode === 'gradient') {
        const gain = 0.35 + 0.65 * (0.55 * (x / width) + 0.45 * (y / height));
        v = v * gain;
      } else if (mode === 'shadow') {
        const dx = (x - width * 0.35) / (width * 0.75);
        const dy = (y - height * 0.35) / (height * 0.75);
        const gain = Math.max(0.28, Math.min(1.0, 1.05 - 0.65 * Math.hypot(dx, dy)));
        v = v * gain;
      } else if (mode === 'low_contrast') {
        v = 75 + (v / 255) * (180 - 75);
      }
      const g = Math.max(0, Math.min(255, Math.round(v)));
      out[o] = g; out[o + 1] = g; out[o + 2] = g; out[o + 3] = 255;
    }
  }
  return { data: out, width, height };
}

function renderMatrixToRgba(matrix, scale = 6, border = 4) {
  const modules = matrix.length;
  const side = (modules + border * 2) * scale;
  const data = new Uint8ClampedArray(side * side * 4).fill(255);
  for (let my = 0; my < modules; my++) {
    for (let mx = 0; mx < modules; mx++) {
      if (!matrix[my][mx]) continue;
      for (let dy = 0; dy < scale; dy++) {
        for (let dx = 0; dx < scale; dx++) {
          const x = (mx + border) * scale + dx;
          const y = (my + border) * scale + dy;
          const o = (y * side + x) * 4;
          data[o] = 0; data[o + 1] = 0; data[o + 2] = 0; data[o + 3] = 255;
        }
      }
    }
  }
  return { data, width: side, height: side };
}

// Re-encode modified 1253-byte PQ address payload with valid SHA-256 checksum
const CHARSET = 'qpzry9x8gf2tvdw0s3jn54khce6mua7l';
function encodePqRaw(rawBytes) {
  let out = 'aspis1', acc = 0, bits = 0;
  for (const b of rawBytes) {
    acc = (acc << 8) | b;
    bits += 8;
    while (bits >= 5) {
      bits -= 5;
      out += CHARSET[(acc >>> bits) & 31];
    }
  }
  if (bits > 0) out += CHARSET[(acc << (5 - bits)) & 31];
  return out;
}

function decodePqToRaw(addr) {
  const dataPart = addr.slice(6);
  const raw = new Uint8Array(1253);
  let acc = 0, bits = 0, idx = 0;
  for (const ch of dataPart) {
    acc = (acc << 5) | CHARSET.indexOf(ch);
    bits += 5;
    if (bits >= 8) {
      bits -= 8;
      raw[idx++] = (acc >>> bits) & 0xff;
      acc &= (1 << bits) - 1;
    }
  }
  return raw;
}

function recomputeChecksum(raw) {
  const domain = new TextEncoder().encode('aspis:pq-address:checksum:v2');
  const buf = new Uint8Array(domain.length + 1249);
  buf.set(domain, 0);
  buf.set(raw.subarray(0, 1249), domain.length);
  raw.set(crypto.createHash('sha256').update(buf).digest().subarray(0, 4), 1249);
  return raw;
}

test('kit QR PNGs decode and validate to exact addresses and fingerprints', async () => {
  for (const v of TEST_VECTORS) {
    const png = fs.readFileSync(path.join(KIT_DIR, v.qr_png));
    const img = decodePngRgba(png);
    const decoded = await decodeRgba(img.data, img.width, img.height);
    assert.equal(decoded, v.qr_uppercase, `${v.slug}: decoded QR text matches uppercase vector`);

    const parsedUpper = await parsePqAddress(decoded);
    assert.equal(parsedUpper.ok, true, `${v.slug}: uppercase QR address validates`);
    assert.equal(parsedUpper.address, v.address);
    assert.equal(parsedUpper.fingerprintGrouped, v.fingerprint_grouped);

    const parsedLower = await parsePqAddress(v.address);
    assert.equal(parsedLower.ok, true);
    assert.deepEqual(parsedLower, parsedUpper);

    const wrapped = `  ${decoded.slice(0, 500)}\n\t${decoded.slice(500, 1200)}  \r\n${decoded.slice(1200)}  `;
    const parsedWrapped = await parsePqAddress(wrapped);
    assert.equal(parsedWrapped.ok, true);
    assert.equal(parsedWrapped.address, v.address);
    assert.equal(parsedWrapped.fingerprintGrouped, v.fingerprint_grouped);
  }
});

test('parsePqAddress agrees byte-for-byte with compiled WASM flow_identity_from_seed and pq_address_inspect', async () => {
  for (const byteVal of [0x11, 0x22, 0x33]) {
    const seed = new Uint8Array(32).fill(byteVal);
    const id = JSON.parse(flow_identity_from_seed(seed));
    const pLower = await parsePqAddress(id.address);
    const pUpper = await parsePqAddress(id.address.toUpperCase());
    const direct = JSON.parse(pq_address_inspect(id.address));

    assert.equal(pLower.ok, true);
    assert.equal(direct.ok, true);
    assert.equal(pLower.address, id.address);
    assert.equal(pLower.fingerprintGrouped, id.fingerprint);
    assert.equal(pLower.ownerHex, id.owner);
    assert.equal(pLower.xwingPublicHex, id.xwing_public);
    assert.equal(direct.canonical, id.address);
    assert.equal(direct.fingerprint, id.fingerprint);
    assert.deepEqual(pUpper, pLower);
  }
});

test('degraded v27-L phone-photo QR suite decode-and-validate rates', async () => {
  const categories = {};
  const record = (cat, ok) => {
    categories[cat] ??= { ok: 0, total: 0 };
    categories[cat].total++;
    if (ok) categories[cat].ok++;
  };

  for (const v of TEST_VECTORS) {
    const qr = decodePngRgba(fs.readFileSync(path.join(KIT_DIR, v.qr_png)));
    const base1080 = placeScaled(qr, 1080, 1080, 720);
    const baseRot = placeScaled(qr, 1080, 1080, 680);

    const cases = [
      ['clean', qr],
      ['phone_scale', placeScaled(qr, 640, 480, 420)],
      ['phone_scale', placeScaled(qr, 1280, 720, 580)],
      ['phone_scale', placeScaled(qr, 1080, 1080, 760)],
      ['phone_scale', placeScaled(qr, 400, 400, 400)],
      ['blur', gaussianBlur(base1080, 0.8)],
      ['blur', gaussianBlur(base1080, 1.2)],
      ['blur', gaussianBlur(base1080, 1.6)],
      ['rotation', rotateImage(baseRot, 5)],
      ['rotation', rotateImage(baseRot, -10)],
      ['rotation', rotateImage(baseRot, 15)],
      ['perspective', perspectiveWarp(qr, 1080, 1080, 680, [[0.06, 0.03], [-0.06, 0.03], [0.02, -0.02], [-0.02, -0.02]])],
      ['perspective', perspectiveWarp(qr, 1080, 1080, 680, [[0.11, 0.05], [-0.11, 0.05], [0.04, -0.03], [-0.04, -0.03]])],
      ['perspective', perspectiveWarp(qr, 1080, 1080, 680, [[0.02, 0.08], [-0.04, 0.01], [-0.04, -0.01], [0.02, -0.08]])],
      ['uneven_light', unevenLight(base1080, 'gradient')],
      ['uneven_light', unevenLight(base1080, 'shadow')],
      ['uneven_light', unevenLight(base1080, 'low_contrast')],
      [
        'combined_phone',
        gaussianBlur(
          unevenLight(
            rotateImage(
              perspectiveWarp(qr, 1280, 720, 560, [[0.05, 0.02], [-0.05, 0.02], [0.01, -0.02], [-0.01, -0.02]]),
              7
            ),
            'gradient'
          ),
          0.7
        ),
      ],
    ];

    for (const [cat, img] of cases) {
      const text = await decodeRgba(img.data, img.width, img.height);
      const parsed = text ? await parsePqAddress(text) : { ok: false };
      const hit = parsed.ok && parsed.address === v.address && parsed.fingerprintGrouped === v.fingerprint_grouped;
      record(cat, hit);
    }
  }

  let totalOk = 0, totalN = 0;
  for (const [cat, { ok, total }] of Object.entries(categories)) {
    totalOk += ok; totalN += total;
    console.log(`  [degraded] ${cat.padEnd(15)} ${ok}/${total} (${((100 * ok) / total).toFixed(0)}%)`);
  }
  console.log(`  [degraded] TOTAL           ${totalOk}/${totalN} (${((100 * totalOk) / totalN).toFixed(1)}%)`);

  assert.equal(categories.clean.ok, 3);
  assert.equal(categories.phone_scale.ok, 12);
  assert.equal(categories.blur.ok, 9);
  assert.equal(categories.rotation.ok, 9);
  assert.equal(categories.uneven_light.ok, 9);
  assert.equal(categories.combined_phone.ok, 3);
  assert.ok(categories.perspective.ok >= 3, 'mild perspective decodes 3/3');
});

test('rejects Solana Pay, plain Solana address, arbitrary text, truncated, altered, and malformed addresses', async () => {
  const alice = TEST_VECTORS[0].address;

  const solPay = await parsePqAddress('solana:9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin?amount=0.5');
  assert.equal(solPay.ok, false);
  assert.equal(solPay.code, 'solana_pay');
  assert.match(solPay.message, /Solana Pay/i);

  const solAddr = await parsePqAddress('9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin');
  assert.equal(solAddr.ok, false);
  assert.equal(solAddr.code, 'solana_address');
  assert.match(solAddr.message, /Solana address/i);

  for (const junk of ['hello world', 'https://example.com', '{"a":1}', 'bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4']) {
    const r = await parsePqAddress(junk);
    assert.equal(r.ok, false);
    assert.equal(r.code, 'invalid_prefix');
  }

  assert.equal((await parsePqAddress('')).code, 'empty');
  assert.equal((await parsePqAddress('   \n\t ')).code, 'empty');

  // Truncated and oversized Aspis addresses
  assert.equal((await parsePqAddress(alice.slice(0, 2010))).code, 'truncated');
  assert.equal((await parsePqAddress(alice.slice(0, 100))).code, 'truncated');
  assert.equal((await parsePqAddress('aspis1')).code, 'truncated');
  assert.equal((await parsePqAddress(alice + 'q')).code, 'too_long');

  // Invalid character (excluded Bech32 chars b, i, o, 1 and punctuation)
  for (const badChar of ['b', 'i', 'o', '1', '!']) {
    const mutated = alice.slice(0, 20) + badChar + alice.slice(21);
    const r = await parsePqAddress(mutated);
    assert.equal(r.ok, false);
    assert.equal(r.code, 'invalid_character');
  }

  // Single-character alteration at byte 0 (version) fails version check; elsewhere caught by SHA-256 checksum
  {
    const mutatedVer = alice.slice(0, 6) + (alice[6] === 'q' ? 'p' : 'q') + alice.slice(7);
    assert.equal((await parsePqAddress(mutatedVer)).code, 'unsupported_version');
  }
  for (const pos of [8, 500, 1500, 2008]) {
    const orig = alice[pos];
    const alt = orig === 'q' ? 'p' : 'q';
    const mutated = alice.slice(0, pos) + alt + alice.slice(pos + 1);
    const r = await parsePqAddress(mutated);
    assert.equal(r.ok, false);
    assert.equal(r.code, 'checksum_mismatch');
  }

  // Non-canonical trailing padding bit (last character flips bit 0)
  const lastIdx = CHARSET.indexOf(alice[2010]);
  const badPad = alice.slice(0, 2010) + CHARSET[lastIdx ^ 1];
  assert.equal((await parsePqAddress(badPad)).code, 'non_canonical_padding');

  // Wrong version byte with valid recomputed checksum
  const rawVer = decodePqToRaw(alice);
  rawVer[0] = 0x01;
  recomputeChecksum(rawVer);
  assert.equal((await parsePqAddress(encodePqRaw(rawVer))).code, 'unsupported_version');

  // Non-canonical M31 owner_key limb (0x7fffffff) with valid recomputed checksum
  const rawOwner = decodePqToRaw(alice);
  rawOwner[1] = 0xff; rawOwner[2] = 0xff; rawOwner[3] = 0xff; rawOwner[4] = 0x7f;
  recomputeChecksum(rawOwner);
  assert.equal((await parsePqAddress(encodePqRaw(rawOwner))).code, 'invalid_owner_key');

  // Invalid FIPS 203 §7.2 ML-KEM-768 coefficient (>= 3329) with valid recomputed checksum
  const rawKem = decodePqToRaw(alice);
  // Set first 12-bit coeff d0 = 3329 (0x0d01): b0 = 0x01, low nibble of b1 = 0x0d
  rawKem[33] = 0x01;
  rawKem[34] = (rawKem[34] & 0xf0) | 0x0d;
  recomputeChecksum(rawKem);
  assert.equal((await parsePqAddress(encodePqRaw(rawKem))).code, 'invalid_xwing_key');

  // Full QR decode-then-reject for Solana Pay and plain Solana QR codes
  for (const [payload, expectedCode] of [
    ['solana:9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin?amount=1', 'solana_pay'],
    ['9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin', 'solana_address'],
    ['not an address at all', 'invalid_prefix'],
  ]) {
    const img = renderMatrixToRgba(encodeQR(payload, 'raw'));
    const decoded = await decodeRgba(img.data, img.width, img.height);
    assert.equal(decoded, payload);
    const parsed = await parsePqAddress(decoded);
    assert.equal(parsed.ok, false);
    assert.equal(parsed.code, expectedCode);
  }
});

// Build minimal synthetic JPEG headers containing APP1 EXIF Orientation + SOF0 dimensions.
function makeSyntheticExifJpeg(orientation, littleEndian = true, sofW = 4032, sofH = 3024) {
  const buf = new Uint8Array(64);
  const dv = new DataView(buf.buffer);
  let p = 0;
  // SOI
  buf[p++] = 0xff; buf[p++] = 0xd8;
  // APP1 EXIF (length = 2 + 6 + 8 + 2 + 12 + 4 = 34)
  buf[p++] = 0xff; buf[p++] = 0xe1;
  dv.setUint16(p, 34, false); p += 2;
  // "Exif\0\0"
  buf.set([0x45, 0x78, 0x69, 0x66, 0x00, 0x00], p); p += 6;
  // TIFF header
  const tiff = p;
  if (littleEndian) { buf[p++] = 0x49; buf[p++] = 0x49; }
  else { buf[p++] = 0x4d; buf[p++] = 0x4d; }
  dv.setUint16(p, 42, littleEndian); p += 2;
  dv.setUint32(p, 8, littleEndian); p += 4;
  // IFD0: 1 entry (0x0112 = Orientation)
  dv.setUint16(p, 1, littleEndian); p += 2;
  dv.setUint16(p, 0x0112, littleEndian); p += 2;
  dv.setUint16(p, 3, littleEndian); p += 2; // SHORT
  dv.setUint32(p, 1, littleEndian); p += 4; // count 1
  dv.setUint16(p, orientation, littleEndian); p += 2;
  p += 2; // padding
  dv.setUint32(p, 0, littleEndian); p += 4; // next IFD
  assert.equal(p - tiff, 26);
  // SOF0 segment (length = 11: 2 len + 1 prec + 2 H + 2 W + 1 ncomp + 3 comp spec)
  buf[p++] = 0xff; buf[p++] = 0xc0;
  dv.setUint16(p, 11, false); p += 2;
  buf[p++] = 8; // precision
  dv.setUint16(p, sofH, false); p += 2;
  dv.setUint16(p, sofW, false); p += 2;
  buf[p++] = 1; // 1 component
  buf[p++] = 1; buf[p++] = 0x11; buf[p++] = 0; // comp spec
  // EOI
  buf[p++] = 0xff; buf[p++] = 0xd9;
  return buf.subarray(0, p);
}

test('EXIF orientation parser (LE/BE) and RGBA orientation transforms decode mirrored/rotated QRs', async () => {
  for (let ori = 1; ori <= 8; ori++) {
    for (const le of [true, false]) {
      const hdr = makeSyntheticExifJpeg(ori, le, 4032, 3024);
      const info = readJpegHeaderInfo(hdr);
      assert.equal(info.orientation, ori, `ori=${ori} le=${le}`);
      assert.equal(info.sofWidth, 4032);
      assert.equal(info.sofHeight, 3024);
      assert.equal(readExifOrientation(hdr), ori);
    }
  }
  // Non-JPEG returns default orientation 1
  assert.equal(readExifOrientation(new Uint8Array([0x89, 0x50, 0x4e, 0x47])), 1);

  // Verify inverse orientation restores a mirrored/rotated kit QR so decodePhotoRgba reads it cleanly.
  const alice = TEST_VECTORS[0];
  const qr = decodePngRgba(fs.readFileSync(path.join(KIT_DIR, alice.qr_png)));
  const placed = placeScaled(qr, 960, 720, 620);
  // Inverse EXIF map: 1->1, 2->2, 3->3, 4->4, 5->5, 6->8, 7->7, 8->6
  const invMap = { 1: 1, 2: 2, 3: 3, 4: 4, 5: 5, 6: 8, 7: 7, 8: 6 };
  for (const ori of [2, 3, 6, 8]) {
    const rawStored = applyExifOrientationToRgba(placed.data, placed.width, placed.height, invMap[ori]);
    const decoded = await decodePhotoRgba(rawStored.data, rawStored.width, rawStored.height, { orientation: ori });
    assert.equal(decoded, alice.qr_uppercase, `decodePhotoRgba failed for EXIF orientation=${ori}`);
  }
});

test('multi-pass photo and live pipelines decode screen-moire, banding, off-center tiles, and report progress', async () => {
  const alice = TEST_VECTORS[0];
  const qr = decodePngRgba(fs.readFileSync(path.join(KIT_DIR, alice.qr_png)));

  // 1. Off-centre QR placed in bottom-right quadrant of a 2400x1800 frame (tests 2x2 overlapping tiles + high-res crop)
  const offFrame = makeGrayRgba(2400, 1800, 32);
  const sub = placeScaled(qr, 740, 740, 700, 220);
  const ox = 1580, oy = 980;
  for (let y = 0; y < sub.height; y++) {
    offFrame.data.set(
      sub.data.subarray(y * sub.width * 4, (y + 1) * sub.width * 4),
      ((oy + y) * offFrame.width + ox) * 4
    );
  }
  const progressSteps = [];
  const offDecoded = await decodePhotoRgba(offFrame.data, offFrame.width, offFrame.height, {
    onProgress: msg => progressSteps.push(msg),
    timeBudgetMs: 6000,
  });
  assert.equal(offDecoded, alice.qr_uppercase, 'off-centre 2x2 tiled photo should decode');
  assert.ok(progressSteps.length >= 1, 'progress callback should be invoked');

  // 2. Laptop-screen subpixel RGB stripe moire + rolling-shutter horizontal banding on 1920x1080 live frame
  const base = placeScaled(qr, 1920, 1080, 620, 30);
  const moire = new Uint8ClampedArray(base.data.length);
  for (let y = 0; y < base.height; y++) {
    const band = 1.0 - 0.18 * (0.5 + 0.5 * Math.sin((2 * Math.PI * 4.5 * y) / base.height));
    const rowGap = y % 3 === 2 ? 0.84 : 1.0;
    for (let x = 0; x < base.width; x++) {
      const o = (y * base.width + x) * 4;
      const v = (28 + (base.data[o] / 255) * 205) * band * rowGap;
      const phase = x % 3;
      moire[o] = Math.min(255, Math.round(v * (phase === 0 ? 1.18 : 0.72)));
      moire[o + 1] = Math.min(255, Math.round(v * (phase === 1 ? 1.18 : 0.72)));
      moire[o + 2] = Math.min(255, Math.round(v * (phase === 2 ? 1.18 : 0.72)));
      moire[o + 3] = 255;
    }
  }
  const liveDecoded = await decodeLiveFrameRgba(moire, base.width, base.height);
  assert.equal(liveDecoded, alice.qr_uppercase, 'live multi-pass pipeline should decode screen moire + refresh banding');
});

test('one parser: kit addresses match Rust aspis-pq-notes crate, every rejected mutation refused by WASM export, and wasm failure fails closed', async () => {
  // Compute kit vectors directly from the Rust aspis-pq-notes crate itself.
  const rustOut = execFileSync(
    'cargo',
    [
      'run',
      '--release',
      '--locked',
      '--quiet',
      '--manifest-path',
      path.join(REPO_ROOT, 'crates/aspis-pq-notes/Cargo.toml'),
      '--example',
      'phone_test_vectors',
    ],
    { encoding: 'utf8', cwd: REPO_ROOT, stdio: ['ignore', 'pipe', 'pipe'] }
  );
  const rustVectors = JSON.parse(rustOut);
  assert.equal(rustVectors.length, 3);
  assert.deepEqual(
    rustVectors.map(v => v.fingerprint_grouped),
    ['QR8C-46ZE', 'PRUH-QQ9U', 'WYVM-Z352']
  );

  for (let i = 0; i < rustVectors.length; i++) {
    const rv = rustVectors[i];
    const kv = TEST_VECTORS[i];
    assert.equal(kv.address, rv.address);
    assert.equal(kv.fingerprint_grouped, rv.fingerprint_grouped);

    const directLower = JSON.parse(pq_address_inspect(rv.address));
    const directUpper = JSON.parse(pq_address_inspect(rv.qr_uppercase));
    assert.equal(directLower.ok, true);
    assert.equal(directLower.canonical, rv.address);
    assert.equal(directLower.fingerprint, rv.fingerprint_grouped);
    assert.equal(directLower.fingerprint_raw, rv.fingerprint);
    assert.deepEqual(directUpper, directLower);

    const pageRes = await parsePqAddress(rv.qr_uppercase);
    assert.equal(pageRes.ok, true);
    assert.equal(pageRes.address, rv.address);
    assert.equal(pageRes.fingerprintGrouped, rv.fingerprint_grouped);
    assert.equal(pageRes.fingerprint, rv.fingerprint);
  }

  // Every rejected kind must be refused directly by the WASM export pq_address_inspect (not JS).
  const alice = rustVectors[0].address;
  const lastIdx = CHARSET.indexOf(alice[2010]);
  const badPad = alice.slice(0, 2010) + CHARSET[lastIdx ^ 1];
  const badChar = alice.slice(0, 20) + 'b' + alice.slice(21);
  const badChecksum = alice.slice(0, 500) + (alice[500] === 'q' ? 'p' : 'q') + alice.slice(501);

  const rawVer = decodePqToRaw(alice);
  rawVer[0] = 0x01;
  recomputeChecksum(rawVer);

  const rawOwner = decodePqToRaw(alice);
  rawOwner[1] = 0xff; rawOwner[2] = 0xff; rawOwner[3] = 0xff; rawOwner[4] = 0x7f;
  recomputeChecksum(rawOwner);

  const rawKem = decodePqToRaw(alice);
  rawKem[33] = 0x01;
  rawKem[34] = (rawKem[34] & 0xf0) | 0x0d;
  recomputeChecksum(rawKem);

  const exportRejectCases = [
    ['empty', ''],
    ['empty', '   \n\t '],
    ['invalid_prefix', 'solana:9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin?amount=0.5'],
    ['invalid_prefix', '9xQeWvG816bUx9EPjHmaT23yvVM2ZWbrrpZb9PusVFin'],
    ['invalid_prefix', 'not an aspis address'],
    ['truncated', alice.slice(0, 2010)],
    ['too_long', alice + 'q'],
    ['invalid_character', badChar],
    ['non_canonical_padding', badPad],
    ['unsupported_version', encodePqRaw(rawVer)],
    ['checksum_mismatch', badChecksum],
    ['invalid_owner_key', encodePqRaw(rawOwner)],
    ['invalid_xwing_key', encodePqRaw(rawKem)],
  ];
  for (const [expectedCode, sample] of exportRejectCases) {
    const out = JSON.parse(pq_address_inspect(sample));
    assert.equal(out.ok, false, `pq_address_inspect must reject ${expectedCode}`);
    assert.equal(out.code, expectedCode, `pq_address_inspect code mismatch for ${expectedCode}`);
  }

  // If WASM cannot initialise, parsePqAddress fails closed with no silent JS fallback.
  const failed = await parsePqAddress(alice, {
    initWasm: async () => { throw new Error('wasm load failed'); },
  });
  assert.equal(failed.ok, false);
  assert.equal(failed.code, 'wasm_unavailable');
  assert.match(failed.message, /could not start/i);
});

test('grep check: web/pq-address.js contains no copied Aspis validation constants or JS SHA-256', () => {
  const src = fs.readFileSync(path.join(REPO_ROOT, 'demo-solflare-browser/web/pq-address.js'), 'utf8');
  assert.match(src, /\bpq_address_inspect\b/, 'pq-address.js must call the WASM export pq_address_inspect');
  const forbidden = [
    ['ML-KEM modulus 3329', /\b3329\b/],
    ['checksum domain string', /aspis:pq-address:checksum:v2/],
    ['fingerprint domain string', /aspis:pq-address:fingerprint:v2/],
    ['M31 prime constant', /0x7fffffff|2147483647/i],
    ['SHA-256 round constant', /0x428a2f98/i],
    ['Bech32 data alphabet', /qpzry9x8gf2tvdw0s3jn54khce6mua7l/i],
    ['raw payload length 1253', /\b1253\b/],
    ['encoded length 2011', /\b2011\b/],
  ];
  for (const [label, re] of forbidden) {
    assert.equal(re.test(src), false, `pq-address.js must not contain copied rule (${label})`);
  }
});

test('isEmbeddedWebView classifies real browser and embedded web-view user agents', () => {
  const cases = [
    [
      'iPhone Safari',
      'Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Mobile/15E148 Safari/604.1',
      5,
      false,
    ],
    [
      'iPad Safari (classic UA)',
      'Mozilla/5.0 (iPad; CPU OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Mobile/15E148 Safari/604.1',
      5,
      false,
    ],
    [
      'iPadOS Safari (desktop-mode UA)',
      'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Safari/605.1.15',
      5,
      false,
    ],
    [
      'iPhone Chrome (CriOS with Safari token)',
      'Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) CriOS/125.0.6422.80 Mobile/15E148 Safari/604.1',
      5,
      false,
    ],
    [
      'iPhone Chrome (CriOS without Safari token)',
      'Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) CriOS/125.0.6422.80 Mobile/15E148',
      5,
      false,
    ],
    [
      'iPhone Firefox (FxiOS with Safari token)',
      'Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) FxiOS/126.0 Mobile/15E148 Safari/605.1.15',
      5,
      false,
    ],
    [
      'iPhone Firefox (FxiOS without Safari token)',
      'Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) FxiOS/126.0 Mobile/15E148',
      5,
      false,
    ],
    [
      'iPhone WKWebView app (no Safari token)',
      'Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Mobile/15E148',
      5,
      true,
    ],
    [
      'iPad WKWebView app (classic UA, no Safari token)',
      'Mozilla/5.0 (iPad; CPU OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Mobile/15E148',
      5,
      true,
    ],
    [
      'iPadOS WKWebView app (desktop-mode UA, touch > 1, no Safari token)',
      'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko)',
      5,
      true,
    ],
    [
      'Solflare iOS in-app browser (WKWebView)',
      'Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Mobile/15E148 Solflare/1.18.0',
      5,
      true,
    ],
    [
      'Solflare iOS in-app browser (with Safari token)',
      'Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Mobile/15E148 Safari/604.1 Solflare/1.18.0',
      5,
      true,
    ],
    [
      'Phantom iOS in-app browser',
      'Mozilla/5.0 (iPhone; CPU iPhone OS 17_5 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Mobile/15E148 Phantom/24.12.0',
      5,
      true,
    ],
    [
      'Phantom Android in-app browser (with Chrome token)',
      'Mozilla/5.0 (Linux; Android 14; Pixel 8) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/125.0.6422.165 Mobile Safari/537.36 Phantom/24.12.0',
      5,
      true,
    ],
    [
      'Android Chrome',
      'Mozilla/5.0 (Linux; Android 14; Pixel 8) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/125.0.6422.165 Mobile Safari/537.36',
      5,
      false,
    ],
    [
      'Android Firefox',
      'Mozilla/5.0 (Android 14; Mobile; rv:126.0) Gecko/126.0 Firefox/126.0',
      5,
      false,
    ],
    [
      'Android WebView (; wv) form)',
      'Mozilla/5.0 (Linux; Android 14; Pixel 8 Build/AP1A.240505.005; wv) AppleWebKit/537.36 (KHTML, like Gecko) Version/4.0 Chrome/125.0.6422.165 Mobile Safari/537.36',
      5,
      true,
    ],
    [
      'Android WebView (Version/x.x Chrome form without ; wv))',
      'Mozilla/5.0 (Linux; Android 13; SM-S918B) AppleWebKit/537.36 (KHTML, like Gecko) Version/4.0 Chrome/124.0.6367.179 Mobile Safari/537.36',
      5,
      true,
    ],
    [
      'Desktop Chrome (macOS)',
      'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/125.0.0.0 Safari/537.36',
      0,
      false,
    ],
    [
      'Desktop Chrome (Linux)',
      'Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/125.0.0.0 Safari/537.36',
      0,
      false,
    ],
    [
      'Desktop Safari (macOS)',
      'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/17.5 Safari/605.1.15',
      0,
      false,
    ],
    [
      'Desktop Firefox (macOS)',
      'Mozilla/5.0 (Macintosh; Intel Mac OS X 10.15; rv:126.0) Gecko/20100101 Firefox/126.0',
      0,
      false,
    ],
    [
      'Desktop Firefox (Windows)',
      'Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:126.0) Gecko/20100101 Firefox/126.0',
      0,
      false,
    ],
    ['Empty UA string', '', 0, false],
  ];

  for (const [label, ua, touchPoints, expected] of cases) {
    assert.equal(isEmbeddedWebView(ua, touchPoints), expected, `${label} (with touchPoints=${touchPoints})`);
    if (touchPoints === 0 || !/\bMacintosh\b/.test(ua)) {
      assert.equal(isEmbeddedWebView(ua), expected, `${label} (single-arg pure call)`);
    }
  }
});
