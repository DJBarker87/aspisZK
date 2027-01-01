import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {filterSpendableNotes} from '../web/dupnf.js';

const worker = fs.readFileSync(new URL('../web/flow-worker.js', import.meta.url), 'utf8');
const balance = fs.readFileSync(new URL('../web/balance.js', import.meta.url), 'utf8');

test('owner predicate accepts every resolved note of a key-tree account', () => {
  const notes = [
    {owner: 'aa', salt: '01', value: 5, nullifier: 'n1', status: 'unspent'},
    {owner: 'bb', salt: '02', value: 7, nullifier: 'n2', status: 'unspent'},
  ];
  assert.equal(filterSpendableNotes(notes, [], 'aa').length, 1);
  assert.equal(filterSpendableNotes(notes, [], () => true).length, 2);
});

test('scan and balance steps send no receipt; errors are reduced to a fixed word', () => {
  assert.match(worker, /if\(!\['scan','balance'\]\.includes\(data\.step\)\)\{/);
  assert.match(worker, /receiptOutcome\.error=receiptOutcome\.error\?'failed':null/);
  assert.equal(/scanned:/.test(worker.slice(worker.indexOf('const receiptOutcome={'), worker.indexOf('};', worker.indexOf('const receiptOutcome={')))), false);
});

test('a payment reserves its input note before submit and clears it only on a known outcome', () => {
  const reserve = worker.indexOf("secretBridge.store(skey+'-pending-spend',pendingRec)");
  const submit = worker.indexOf("fetch(relay+'/submit/async'");
  assert.ok(reserve > 0 && reserve < submit, 'record is written before the submit request');
  assert.match(worker, /await guardPending\(\)/);
  // 409 and 429 are definite refusals; anything else stays reserved.
  assert.match(worker, /sub\.status===409\)\{secretBridge\.store\(skey\+'-pending-spend',null\)/);
  assert.match(worker, /sub\.status===429\)\{secretBridge\.store\(skey\+'-pending-spend',null\)/);
  assert.match(worker, /Outcome unknown \(\$\{sub\.status\}\)/);
});

test('coin selection is uniform among sufficient notes and keys are per note', () => {
  assert.match(worker, /keys_pick_uniform\(JSON\.stringify\(list\.map\(n=>n\.value\)\)/);
  assert.match(worker, /keys_note_nk_split\(identity\.master/);
  assert.match(worker, /flow_notes_split\(/);
  assert.equal(/flow_notes\(/.test(worker), false);
});

test('the scan cursor depends only on public pool history', () => {
  // `until` is the newest pool signature of the previous scan; no note, key or address enters it.
  const m = balance.match(/getSignaturesForAddress',\[[^\]]*\]/s)[0];
  assert.equal(/identity|spending|scanState|master|ivk/.test(m), false);
  assert.match(balance, /bridge\.poolIndex\(base\|\|''\)/);
});
