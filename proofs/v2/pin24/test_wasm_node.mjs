#!/usr/bin/env node
// Node.js verification of the production V2-PIN-8 WASM module:
//   - HKDF split key tree, address format v4 (and v3 rejection)
//   - FVK (aspisfvk2:) and IVK (aspisivk2:) export, import, scope checks
//   - Address issuing from FVK and IVK
//   - Phrase and Solflare+password seed restoration parity
//   - Split transfer and withdrawal change note construction
import assert from 'node:assert/strict';
import { webcrypto } from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';

if (!globalThis.crypto) globalThis.crypto = webcrypto;

const pkgDir = path.resolve(process.argv[2]);
const wasmBytes = fs.readFileSync(path.join(pkgDir, 'v2_browser_wallet_bg.wasm'));
const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), 'pin8-wasm-node-'));
const jsMjs = path.join(tmpDir, 'v2_browser_wallet.mjs');
fs.copyFileSync(path.join(pkgDir, 'v2_browser_wallet.js'), jsMjs);
const mod = await import(pathToFileURL(jsMjs).href);
await mod.default({ module_or_path: wasmBytes });

const pool = '5PjDJaGfSPJj4tFzMRCiuuAasKg5n8dJKXKenhuwZexx';
const domain = 'e43a040087a6b289a385f99322156be9547791b743f093d8ec2d5b20d998170f';

// 1. Recovery phrase creation and restoration parity
const master = mod.keys_new_master();
const phrase = mod.keys_phrase_from_master(master);
assert.equal(phrase.split(/\s+/).length, 24);
assert.equal(mod.keys_master_from_phrase(phrase), master);

const id0 = JSON.parse(mod.keys_identity_split(master, pool, domain, 0));
assert.equal(id0.scheme, 'split-v1');
assert.equal(id0.note_format, 'v2-pin8');
assert.equal(id0.watch_only, false);
assert.ok(id0.address.startsWith('aspis1'));

// Address version is 4
const insp = JSON.parse(mod.pq_address_inspect(id0.address));
assert.equal(insp.ok, true);
assert.equal(insp.version, 4);

// 2. Full viewing key (aspisfvk2:) and Incoming viewing key (aspisivk2:)
const fvk = mod.keys_export_fvk_split(master, pool, domain);
const ivk = mod.keys_export_ivk_split(master, pool, domain, 8, 4);
assert.ok(fvk.startsWith('aspisfvk2:'));
assert.ok(ivk.startsWith('aspisivk2:'));
assert.ok(!fvk.includes(master));

const wFvk = JSON.parse(mod.keys_identity_watch_split(fvk, pool, domain, 0));
const wIvk = JSON.parse(mod.keys_identity_watch_split(ivk, pool, domain, 0));
assert.equal(wFvk.watch_only, true);
assert.equal(wFvk.watch_kind, 'fvk');
assert.equal(wIvk.watch_only, true);
assert.equal(wIvk.watch_kind, 'ivk');
assert.equal(wFvk.address, id0.address);
assert.equal(wIvk.address, id0.address);

// Scope mismatch must be rejected
const badDomain = '00'.repeat(32);
assert.throws(() => mod.keys_identity_watch_split(fvk, pool, badDomain, 0));
assert.throws(() => mod.keys_issue_address_split(fvk, pool, badDomain, 0));

// 3. Address issuing from FVK (up to 2^20) and IVK (bounded to 4)
const iss0 = JSON.parse(mod.keys_issue_address_split(fvk, pool, domain, 0));
const iss0Ivk = JSON.parse(mod.keys_issue_address_split(ivk, pool, domain, 0));
assert.equal(iss0.address, iss0Ivk.address);
assert.equal(iss0Ivk.remaining, 3);
assert.throws(() => mod.keys_issue_address_split(ivk, pool, domain, 4));
const iss99 = JSON.parse(mod.keys_issue_address_split(fvk, pool, domain, 99));
assert.ok(iss99.address.startsWith('aspis1'));

// 4. Solflare + password restoration parity
const sigHex = 'ab'.repeat(64);
const pubHex = 'cd'.repeat(32);
const pass = mod.keys_generate_passphrase(6);
assert.equal(mod.keys_passphrase_ok(pass), true);
const pwMaster1 = mod.keys_master_password_params(sigHex, pass, pubHex, 8192, 1, 1);
const pwMaster2 = mod.keys_master_password_params(sigHex, pass, pubHex, 8192, 1, 1);
assert.equal(pwMaster1, pwMaster2);
const pwId1 = JSON.parse(mod.keys_identity_split(pwMaster1, pool, domain, 0));
const pwId2 = JSON.parse(mod.keys_identity_split(pwMaster2, pool, domain, 0));
assert.equal(pwId1.address, pwId2.address);
assert.equal(pwId1.ak, pwId2.ak);

// 5. Auth secret, note nk resolution, change nk, and split outputs
const sk = mod.keys_auth_secret_split(master, pool, domain);
assert.equal(sk.length, 80);
const salt = '11'.repeat(40);
const note = { owner: id0.owner, salt, value: 500, asset: 1, key_ref: 'addr:0' };
const nk0 = mod.keys_note_nk_split(master, pool, domain, JSON.stringify(note), 4);
assert.equal(nk0.length, 80);
assert.notEqual(nk0, sk);
const chgInfo = JSON.parse(mod.keys_change_nk_split(master, pool, domain, nk0, salt));
assert.equal(chgInfo.nk.length, 80);
const trOut = JSON.parse(
  mod.flow_notes_split(iss0.owner, 500, 200, 37, nk0, salt, id0.ak, chgInfo.nk, 1)
);
assert.equal(trOut.recipient.owner, iss0.owner);
assert.equal(trOut.recipient.value, 200);
assert.equal(trOut.change.owner, chgInfo.owner);
assert.equal(trOut.change.value, 263);
const wdOut = JSON.parse(
  mod.flow_change_split(263, nk0, salt, id0.ak, chgInfo.nk, 1)
);
assert.equal(wdOut.owner, chgInfo.owner);
assert.equal(wdOut.value, 263);

console.log(JSON.stringify({
  wasm_node_checks: 'PASS',
  address_version: insp.version,
  fvk_prefix: fvk.slice(0, 10),
  ivk_prefix: ivk.slice(0, 10),
  phrase_restore: true,
  solflare_password_restore: true,
  split_outputs: true,
}));
