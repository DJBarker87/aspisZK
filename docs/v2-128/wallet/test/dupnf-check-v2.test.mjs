// node --test dupnf-check-v2.test.mjs : width-24 duplicate-nullifier ("Faerie Gold")
// and per-input-note withdraw-change (commit a323335c43d) regression tests.
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';

const src = fs.readFileSync(new URL('../web/dupnf.js', import.meta.url));
const {
  isSpendableNote,
  filterSpendableDisplayNotes,
  filterSpendableNotes,
  pickSpendableNote,
  pickReceivedNote,
  receivedBannerAmount,
  formatDuplicateNullifierWarning,
  heldAfterSpend,
  withdrawChangeFor,
  settleWithdrawChange,
  storedWithdrawChanges,
} = await import('data:text/javascript;base64,' + src.toString('base64'));

// 40-byte (80-hex-char) width-24 digests
const OWNER = 'aa'.repeat(40);
const KEY = 'kk'.repeat(40);

test('(1) spent note first, then larger duplicate nullifier: balance zero, shadowed, no received banner, warning shown', () => {
  const nf = '11'.repeat(40);
  const spentFirst = { owner: OWNER, value: 100, commitment: 'c1'.repeat(40), nullifier: nf, status: 'spent', spent: true };
  const largerDup = { owner: OWNER, value: 500, commitment: 'c2'.repeat(40), nullifier: nf, status: 'shadowed', spent: true };
  const scanned = [spentFirst, largerDup];

  assert.equal(isSpendableNote(spentFirst), false);
  assert.equal(isSpendableNote(largerDup), false);
  assert.deepEqual(filterSpendableDisplayNotes(scanned), []);
  assert.equal(pickSpendableNote(scanned, [largerDup], OWNER), null);
  assert.equal(pickReceivedNote(scanned, OWNER), null);

  const seen = new Set();
  assert.equal(receivedBannerAmount({ value: 500, commitment: largerDup.commitment, status: 'shadowed', spent: true }, 1, seen), null);
  assert.equal(receivedBannerAmount({ value: 0 }, 1, seen), null);

  const warn = formatDuplicateNullifierWarning([
    {
      commitment: largerDup.commitment,
      value: 500,
      asset: 1,
      reason: 'already_spent_on_chain',
      shadowed: true,
      message: 'Duplicate-nullifier note ignored: shares a nullifier with an already spent note and can never be spent.',
    },
  ]);
  assert.match(warn, /Duplicate-nullifier/);
});

test('(2) two unspent notes with same nullifier and different values: only larger counted and picked, smaller shadowed', () => {
  const nf = '22'.repeat(40);
  const large = { owner: OWNER, value: 700, commitment: 'a1'.repeat(40), nullifier: nf, status: 'unspent', spent: false };
  const small = { owner: OWNER, value: 250, commitment: 'a2'.repeat(40), nullifier: nf, status: 'shadowed', spent: true };
  const scanned = [large, small];

  const disp = filterSpendableDisplayNotes(scanned);
  assert.equal(disp.length, 1);
  assert.equal(disp[0].value, 700);
  assert.equal(pickSpendableNote(scanned, [small], OWNER).commitment, large.commitment);
  const rec = pickReceivedNote(scanned, OWNER);
  assert.equal(rec.commitment, large.commitment);
  assert.equal(receivedBannerAmount({ value: rec.value, commitment: rec.commitment, status: rec.status }, 1, new Set()), 700);
});

test('(3) two notes with same nullifier and SAME value: counted once, duplicate shadowed', () => {
  const nf = '33'.repeat(40);
  const first = { owner: OWNER, value: 400, commitment: 'b1'.repeat(40), nullifier: nf, status: 'unspent', spent: false };
  const dup = { owner: OWNER, value: 400, commitment: 'b1'.repeat(40), nullifier: nf, status: 'shadowed', spent: true };
  const scanned = [first, dup];

  assert.equal(filterSpendableDisplayNotes(scanned).length, 1);
  assert.equal(filterSpendableNotes(scanned, [first], OWNER).length, 1);
  assert.equal(pickReceivedNote(scanned, OWNER).value, 400);
});

test('(4) shadowed note is never offered to payment builder, including when smaller arrives first and larger second', () => {
  const nf = '44'.repeat(40);
  const smallFirst = { owner: OWNER, value: 150, commitment: 'd1'.repeat(40), nullifier: nf, status: 'shadowed', spent: true };
  const largeSecond = { owner: OWNER, value: 900, commitment: 'd2'.repeat(40), nullifier: nf, status: 'unspent', spent: false };
  const staleHeld = [{ owner: OWNER, value: 150, commitment: smallFirst.commitment }];
  const scanned = [smallFirst, largeSecond];

  const spendable = filterSpendableNotes(scanned, staleHeld, OWNER);
  assert.equal(spendable.length, 1);
  assert.equal(spendable[0].commitment, largeSecond.commitment);
  assert.equal(pickSpendableNote(scanned, staleHeld, OWNER).commitment, largeSecond.commitment);
});

test('(5) warning text formatted for single and multiple duplicate-nullifier warnings', () => {
  assert.equal(formatDuplicateNullifierWarning([]), '');
  assert.equal(formatDuplicateNullifierWarning(undefined), '');
  assert.match(formatDuplicateNullifierWarning([{ message: 'Duplicate-nullifier note detected' }]), /Duplicate-nullifier/);
  assert.match(formatDuplicateNullifierWarning([{ message: 'a' }, { message: 'b' }]), /2 duplicate-nullifier notes/);
});

test('(6) ordinary notes with distinct nullifiers are unaffected', () => {
  const n1 = { owner: OWNER, value: 100, commitment: 'e1'.repeat(40), nullifier: '51'.repeat(40), status: 'unspent', spent: false };
  const n2 = { owner: OWNER, value: 250, commitment: 'e2'.repeat(40), nullifier: '52'.repeat(40), status: 'unspent', spent: false };
  const n3 = { owner: OWNER, value: 50, commitment: 'e3'.repeat(40), nullifier: '53'.repeat(40), status: 'spent', spent: true };
  const scanned = [n1, n2, n3];

  const disp = filterSpendableDisplayNotes(scanned);
  assert.equal(disp.length, 2);
  assert.equal(disp.reduce((a, n) => a + n.value, 0), 350);
  assert.equal(pickSpendableNote(scanned, [], OWNER).commitment, n2.commitment);
});

test('(7) shield -> send -> send: held note and scanned copy are one note; never re-spent', () => {
  const salt = (c) => c.repeat(40);
  const heldForm = (s, value) => ({ key: KEY, owner: OWNER, salt: s, value });
  const scannedForm = (s, value, cm, nf, status) => ({ owner: OWNER, salt: s, value, commitment: cm, nullifier: nf, status, spent: status === 'spent' });

  let held = [heldForm(salt('a1'), 100)];
  let scanned = [scannedForm(salt('a1'), 100, 'f1'.repeat(40), '91'.repeat(40), 'unspent')];
  let pick = filterSpendableNotes(scanned, held, OWNER);
  assert.equal(pick.length, 1);

  held = heldAfterSpend(held, pick[0], heldForm(salt('b2'), 49));
  assert.deepEqual(held.map((n) => n.value), [49]);

  scanned = [
    scannedForm(salt('a1'), 100, 'f1'.repeat(40), '91'.repeat(40), 'spent'),
    scannedForm(salt('b2'), 49, 'f2'.repeat(40), '92'.repeat(40), 'unspent'),
  ];
  pick = filterSpendableNotes(scanned, held, OWNER);
  assert.deepEqual(pick.map((n) => n.commitment), ['f2'.repeat(40)]);
});

test('(8) shield 100 twice, withdraw 10 from each: two change notes with different width-24 salts (a323335c43d)', () => {
  const mem = new Map();
  const bridge = {
    load: (k) => (mem.has(k) ? structuredClone(mem.get(k)) : null),
    store: (k, v) => mem.set(k, structuredClone(v)),
  };
  const K = 'v2-run-pool';
  let n = 0;
  const fresh = (value) => () => ({ key: KEY, owner: OWNER, salt: `${(++n).toString(16).padStart(2, '0')}`.repeat(40), value });
  const noteA = { owner: OWNER, salt: 'a1'.repeat(40), value: 100, commitment: 'ca'.repeat(40) };
  const noteB = { owner: OWNER, salt: 'b2'.repeat(40), value: 100, commitment: 'cb'.repeat(40) };

  bridge.store(K + '-withdraw-change', { key: KEY, owner: OWNER, salt: 'ff'.repeat(40), value: 90 });

  const c1 = withdrawChangeFor(bridge, K, noteA, 90, fresh(90));
  assert.equal(withdrawChangeFor(bridge, K, noteA, 90, fresh(90)).salt, c1.salt);
  const c1b = withdrawChangeFor(bridge, K, noteA, 80, fresh(80));
  assert.notEqual(c1b.salt, c1.salt);
  const c1c = withdrawChangeFor(bridge, K, noteA, 90, fresh(90));
  settleWithdrawChange(bridge, K, noteA);

  const c2 = withdrawChangeFor(bridge, K, noteB, 90, fresh(90));
  for (const c of [c1, c1c]) assert.notEqual(c2.salt, c.salt, 'equal withdrawals from two notes never share a change salt');
  assert.notEqual(c2.salt, 'ff'.repeat(40));

  assert.deepEqual(storedWithdrawChanges(bridge, K).map((c) => c.salt).sort(), [c2.salt, 'ff'.repeat(40)].sort());
  settleWithdrawChange(bridge, K, noteB);
  assert.deepEqual(storedWithdrawChanges(bridge, K).map((c) => c.salt), ['ff'.repeat(40)]);

  const heldA = { key: KEY, owner: OWNER, salt: 'a1'.repeat(40), value: 100 };
  const c3 = withdrawChangeFor(bridge, K, heldA, 50, fresh(50));
  assert.equal(withdrawChangeFor(bridge, K, noteA, 50, fresh(50)).salt, c3.salt);
});
