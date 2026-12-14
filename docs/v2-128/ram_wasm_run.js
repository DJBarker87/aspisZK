#!/usr/bin/env node
// Runs a compiled wasm32-unknown-unknown Aspis V2 prover module in Node and
// measures exact linear memory high-water mark (memory.buffer.byteLength),
// process RSS, wall time, exit/error status, and proof SHA-256.
//
// Usage: node ram_wasm_run.js <path/to/module.wasm> [withdrawal|transfer]

const fs = require('fs');
const crypto = require('crypto');

async function main() {
  const wasmPath = process.argv[2];
  const kind = process.argv[3] || 'withdrawal';
  if (!wasmPath) {
    console.error('Usage: node ram_wasm_run.js <module.wasm> [withdrawal|transfer]');
    process.exit(2);
  }

  const bytes = fs.readFileSync(wasmPath);
  const { instance } = await WebAssembly.instantiate(bytes, {});
  const exp = instance.exports;
  const mem = exp.memory;
  const initMem = mem.buffer.byteLength;
  const arity = exp.tree_arity ? exp.tree_arity() : 0;
  const levels = exp.tree_levels ? exp.tree_levels() : 0;

  const t0 = process.hrtime.bigint();
  let rc = 0;
  let trap = null;
  try {
    rc = kind === 'transfer' ? exp.prove_transfer() : exp.prove_withdrawal();
  } catch (e) {
    trap = String(e && e.message ? e.message : e);
  }
  const wallMs = Number(process.hrtime.bigint() - t0) / 1e6;
  const peakLinearBytes = mem.buffer.byteLength;
  const rssBytes = process.memoryUsage().rss;

  let sha256 = null;
  let proofBytes = 0;
  let attempt = null;
  if (trap === null && rc > 0) {
    const ptr = exp.proof_ptr() >>> 0;
    proofBytes = exp.proof_len() >>> 0;
    attempt = exp.last_attempt ? exp.last_attempt() : 0;
    const view = new Uint8Array(mem.buffer, ptr, proofBytes);
    sha256 = crypto.createHash('sha256').update(view).digest('hex');
  }

  const out = {
    node_version: process.version,
    wasm_file_bytes: bytes.length,
    kind,
    arity,
    levels,
    init_linear_bytes: initMem,
    peak_linear_bytes: peakLinearBytes,
    peak_linear_mib: Number((peakLinearBytes / (1024 * 1024)).toFixed(3)),
    node_rss_kib: Math.round(rssBytes / 1024),
    wall_ms: Number(wallMs.toFixed(3)),
    rc,
    trap,
    proof_bytes: proofBytes,
    attempt,
    sha256,
  };
  console.log(JSON.stringify(out, null, 2));
}

main().catch((e) => {
  console.error(e);
  process.exit(1);
});
