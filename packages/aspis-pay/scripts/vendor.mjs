#!/usr/bin/env node
// Copies the browser wallet's JavaScript (v2-browser-wallet/web) and its built WebAssembly bundle into
// packages/aspis-pay/wallet (devnet, Ed25519) and packages/aspis-pay/wallet-edgenet (Edgenet, ML-DSA-44),
// applies the counted textual patches listed in PATCHES to the copy of flow-worker.js only, and writes
// VENDOR.json with the SHA-256 of every source and copy.
//
//   node scripts/vendor.mjs --pkg <devnet pkg dir>
//   node scripts/vendor.mjs --edgenet-pkg <edgenet pkg dir>
//   node scripts/vendor.mjs --check      (verifies wallet/ and wallet-edgenet/ against sources; no writes)
//
// The source files in v2-browser-wallet/ are never modified.
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import {fileURLToPath} from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const pkgRoot = path.resolve(here, '..');
const repoRoot = path.resolve(pkgRoot, '../..');
const webDir = path.join(repoRoot, 'v2-browser-wallet/web');
const outDir = path.join(pkgRoot, 'wallet');
const edgenetOutDir = path.join(pkgRoot, 'wallet-edgenet');

// Unchanged copies (the modules flow-worker.js imports, the prover sub-worker and relayer-config.js).
export const VERBATIM = [
  'balance.js', 'deposit-reconcile.js', 'dest-facts.js', 'dupnf.js', 'expiry.js', 'nonce.js', 'ordinary.js',
  'parallel-upload.js', 'prove-subworker.js', 'relayer-config.js', 'relayer-poll.js', 'rpc_bridge.js', 'split.js',
];
export const PKG_FILES = ['v2_browser_wallet.js', 'v2_browser_wallet_bg.wasm'];

// Each patch must match exactly `count` times in the source of flow-worker.js.
// Note: persist-session-key and clear-session-key were upstreamed into v2-browser-wallet/web/flow-worker.js in Client R19.
export const PATCHES = [
  {
    id: 'sdk-import',
    why: 'import the SDK-only worker steps (new-address, recover-session)',
    find: "import {reconcilePendingDeposit,clearPendingDepositRecords,shouldClearDepositOnError} from './deposit-reconcile.js';\n",
    replace: "import {reconcilePendingDeposit,clearPendingDepositRecords,shouldClearDepositOnError} from './deposit-reconcile.js';\nimport {sdkStep} from './sdk-steps.js';\n",
    count: 1,
  },
  {
    id: 'sdk-steps',
    why: 'dispatch the SDK-only steps inside the worker, where the encrypted store is open',
    find: "    else if(data.step==='identity'){",
    replace: "    else if(sdkStep.has(data.step)){outcome=await sdkStep.run(data.step,{data,identity,bridge,secretBridge,skey,key,splitPool,splitDom,nextAddress,scanSaved});if(!balance)balance={display:{},scan_seconds:0,rpc_calls:[],through_slot:null,cursor:null};}\n    else if(data.step==='identity'){",
    count: 1,
  },
];

const sha = b => createHash('sha256').update(b).digest('hex');
const sri = b => 'sha256-' + createHash('sha256').update(b).digest('base64');

export function patchFlowWorker(src, wasmBytes) {
  let out = src;
  const applied = [];
  for (const p of PATCHES) {
    const n = out.split(p.find).length - 1;
    if (n !== p.count) throw Error(`patch ${p.id}: expected ${p.count} match(es), found ${n}`);
    out = out.split(p.find).join(p.replace);
    applied.push({id: p.id, count: n, why: p.why});
  }
  const m = out.match(/export const WASM_INTEGRITY='(sha256-[A-Za-z0-9+/=]+)';/);
  if (!m) throw Error('WASM_INTEGRITY constant not found');
  const want = sri(wasmBytes);
  let integrity = {source: m[1], bundled: want, replaced: false};
  if (m[1] !== want) {
    out = out.replace(m[0], `export const WASM_INTEGRITY='${want}';`);
    integrity.replaced = true;
    applied.push({id: 'wasm-integrity', count: 1, why: 'integrity constant set to the bundled WebAssembly'});
  }
  return {out, applied, integrity};
}

/** Build a scratch copy of v2-browser-wallet/web with the two Edgenet JS overlays applied. */
function materializeEdgenetWeb() {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), 'aspis-edge-web-'));
  const bw = path.join(tmp, 'v2-browser-wallet');
  fs.cpSync(path.join(repoRoot, 'v2-browser-wallet'), bw, {recursive: true});
  execFileSync('python3', ['-B', path.join(repoRoot, 'proofs/v2/edgenetpq/edgenet_browser_pq_overlay.py'), tmp], {stdio: 'pipe'});
  execFileSync('python3', ['-B', path.join(repoRoot, 'proofs/v2/r17/edgenet_browser_r17_overlay.py'), tmp], {stdio: 'pipe'});
  return {tmp, web: path.join(bw, 'web')};
}

function buildVariant({srcWebDir, destDir, pkgDir, sourcePrefix, note, copySdkHelpers = false}) {
  fs.mkdirSync(path.join(destDir, 'pkg'), {recursive: true});
  const files = [];
  for (const f of VERBATIM) {
    const b = fs.readFileSync(path.join(srcWebDir, f));
    fs.writeFileSync(path.join(destDir, f), b);
    files.push({file: f, source: `${sourcePrefix}/${f}`, source_sha256: sha(b), sha256: sha(b), patched: false});
  }
  if (copySdkHelpers) {
    for (const f of ['engine-worker.js', 'sdk-steps.js']) {
      const b = fs.readFileSync(path.join(outDir, f));
      fs.writeFileSync(path.join(destDir, f), b);
      files.push({file: f, source: `packages/aspis-pay/wallet/${f}`, source_sha256: sha(b), sha256: sha(b), patched: false});
    }
  }
  const wasm = fs.readFileSync(path.join(pkgDir, 'v2_browser_wallet_bg.wasm'));
  for (const f of PKG_FILES) {
    const b = fs.readFileSync(path.join(pkgDir, f));
    fs.writeFileSync(path.join(destDir, 'pkg', f), b);
    files.push({file: `pkg/${f}`, source: `wasm-bindgen output (${f})`, source_sha256: sha(b), sha256: sha(b), patched: false});
  }
  const fwSrc = fs.readFileSync(path.join(srcWebDir, 'flow-worker.js'), 'utf8');
  const {out, applied, integrity} = patchFlowWorker(fwSrc, wasm);
  fs.writeFileSync(path.join(destDir, 'flow-worker.js'), out);
  files.push({file: 'flow-worker.js', source: `${sourcePrefix}/flow-worker.js`, source_sha256: sha(fwSrc), sha256: sha(out), patched: true, patches: applied});
  const record = {
    note,
    wasm: {bytes: wasm.length, sha256: sha(wasm), sri: sri(wasm)},
    wasm_integrity: integrity,
    files,
  };
  fs.writeFileSync(path.join(destDir, 'VENDOR.json'), JSON.stringify(record, null, 2) + '\n');
  return record;
}

function checkVariant(destDir, srcWebDir, sourcePrefix) {
  const rec = JSON.parse(fs.readFileSync(path.join(destDir, 'VENDOR.json'), 'utf8'));
  const problems = [];
  for (const f of rec.files) {
    const copy = fs.readFileSync(path.join(destDir, f.file));
    if (sha(copy) !== f.sha256) problems.push(`${path.basename(destDir)}/${f.file}: copy differs from VENDOR.json`);
    if (f.source.startsWith(sourcePrefix + '/')) {
      const rel = f.source.slice(sourcePrefix.length + 1);
      const src = fs.readFileSync(path.join(srcWebDir, rel));
      if (sha(src) !== f.source_sha256) problems.push(`${path.basename(destDir)}/${f.file}: source ${f.source} changed since vendoring`);
      if (!f.patched && sha(src) !== sha(copy)) problems.push(`${path.basename(destDir)}/${f.file}: not a byte copy of ${f.source}`);
      if (f.patched) {
        const wasm = fs.readFileSync(path.join(destDir, 'pkg/v2_browser_wallet_bg.wasm'));
        const {out} = patchFlowWorker(src.toString('utf8'), wasm);
        if (out !== copy.toString('utf8')) problems.push(`${path.basename(destDir)}/${f.file}: copy is not the patched source`);
      }
    } else if (f.source.startsWith('packages/aspis-pay/wallet/')) {
      const src = fs.readFileSync(path.join(repoRoot, f.source));
      if (sha(src) !== sha(copy)) problems.push(`${path.basename(destDir)}/${f.file}: differs from ${f.source}`);
    }
  }
  return {problems, files: rec.files.length};
}

export function check() {
  const d = checkVariant(outDir, webDir, 'v2-browser-wallet/web');
  const problems = [...d.problems];
  let files = d.files;
  if (fs.existsSync(path.join(edgenetOutDir, 'VENDOR.json'))) {
    const {tmp, web} = materializeEdgenetWeb();
    try {
      const e = checkVariant(edgenetOutDir, web, 'edgenet-overlay(v2-browser-wallet/web)');
      problems.push(...e.problems);
      files += e.files;
    } finally {
      fs.rmSync(tmp, {recursive: true, force: true});
    }
  }
  return {ok: problems.length === 0, problems, files};
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const args = process.argv.slice(2);
  if (args.includes('--check')) {
    const r = check();
    console.log(JSON.stringify(r));
    process.exit(r.ok ? 0 : 1);
  }
  const i = args.indexOf('--pkg');
  const ie = args.indexOf('--edgenet-pkg');
  if (i < 0 && ie < 0) { console.error('usage: vendor.mjs --pkg <dir> | --edgenet-pkg <dir> | --check'); process.exit(2); }
  const out = {};
  if (i >= 0) {
    const r = buildVariant({
      srcWebDir: webDir, destDir: outDir, pkgDir: path.resolve(args[i + 1]),
      sourcePrefix: 'v2-browser-wallet/web',
      note: 'Generated by scripts/vendor.mjs. Every file except flow-worker.js is a byte copy; flow-worker.js carries the listed patches (see upstream/flow-worker-sdk-hooks.patch).',
    });
    out.devnet = {wasm: r.wasm, wasm_integrity: r.wasm_integrity, files: r.files.length};
  }
  if (ie >= 0) {
    const {tmp, web} = materializeEdgenetWeb();
    try {
      const r = buildVariant({
        srcWebDir: web, destDir: edgenetOutDir, pkgDir: path.resolve(args[ie + 1]),
        sourcePrefix: 'edgenet-overlay(v2-browser-wallet/web)',
        note: 'Generated by scripts/vendor.mjs --edgenet-pkg from v2-browser-wallet/web + proofs/v2/edgenetpq/edgenet_browser_pq_overlay.py + proofs/v2/r17/edgenet_browser_r17_overlay.py. flow-worker.js carries the same two SDK patches plus the Edgenet WASM integrity constant.',
        copySdkHelpers: true,
      });
      out.edgenet = {wasm: r.wasm, wasm_integrity: r.wasm_integrity, files: r.files.length};
    } finally {
      fs.rmSync(tmp, {recursive: true, force: true});
    }
  }
  console.log(JSON.stringify(out));
}
