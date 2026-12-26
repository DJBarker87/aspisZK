#!/usr/bin/env node
// Runs Phase 1 wasm32 profiler module in Node and reports per-phase timings,
// linear memory peak, wall time, and proof SHA-256.
const fs = require('fs');
const crypto = require('crypto');
const { performance } = require('perf_hooks');

const PHASE_NAMES = [
  'other',
  'domain_init',
  'trace_masks_and_coeffs',
  'c1_domain_fill',
  'c1_lde_base_27cols',
  'c1_lde_d_col',
  'c1_salts',
  'c1_leaf_hash',
  'c1_merkle_subtrees',
  'c1_merkle_top',
  'c2_copy_helpers_and_coeffs',
  'c2_domain_fill',
  'c2_lde_h1_h2',
  'c2_salts',
  'c2_leaf_hash',
  'c2_merkle_subtrees',
  'c2_merkle_top',
  'sumcheck_10_rounds',
  'ood_and_fold0',
  'folded_domain_fill',
  'folded_lde_q1',
  'folded_salts_active',
  'folded_leaf_hash_active',
  'folded_merkle_all',
  'rank_guards_joint_and_trace',
  'folded_salts_inactive',
  'folded_leaf_hash_inactive',
  'opening_subtree_recomp',
  'opening_assemble_and_cert',
];

async function main() {
  const wasmPath = process.argv[2];
  const kind = process.argv[3] || 'withdrawal';
  const bytes = fs.readFileSync(wasmPath);
  const tStart = performance.now();
  const { instance } = await WebAssembly.instantiate(bytes, {
    env: {
      speed_now_ms: () => performance.now() - tStart,
    },
  });
  const exp = instance.exports;
  const mem = exp.memory;
  const t0 = performance.now();
  const rc = kind === 'transfer' ? exp.prove_transfer() : exp.prove_withdrawal();
  const wallMs = performance.now() - t0;
  const peakLinearBytes = mem.buffer.byteLength;
  const ptr = exp.proof_ptr() >>> 0;
  const len = exp.proof_len() >>> 0;
  const view = new Uint8Array(mem.buffer, ptr, len);
  const sha256 = crypto.createHash('sha256').update(view).digest('hex');
  const n = exp.num_phases();
  const phases = [];
  for (let i = 0; i < n; i++) {
    const ns = Number(exp.phase_ns(i));
    phases.push({ name: PHASE_NAMES[i] || `phase_${i}`, ms: Number((ns / 1e6).toFixed(3)) });
  }
  const traceGenMs = Number((Number(exp.trace_gen_ns()) / 1e6).toFixed(3));
  console.log(JSON.stringify({
    node_version: process.version,
    kind,
    arity: exp.tree_arity(),
    levels: exp.tree_levels(),
    rc,
    proof_bytes: len,
    sha256,
    peak_linear_bytes: peakLinearBytes,
    peak_linear_mib: Number((peakLinearBytes / 1048576).toFixed(3)),
    trace_gen_ms: traceGenMs,
    wall_ms: Number(wallMs.toFixed(3)),
    phases,
  }, null, 2));
}

main().catch((e) => { console.error(e); process.exit(1); });
