// node --test dupnf-check.test.mjs : duplicate-nullifier ("Faerie Gold") page filter tests.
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
} = await import('data:text/javascript;base64,' + src.toString('base64'));

const OWNER = 'aa'.repeat(32);

test('(1) spent note first, then larger duplicate nullifier: balance zero, shadowed, no received banner, warning shown', () => {
  const nf = '11'.repeat(32);
  const spentFirst = { owner: OWNER, value: 100, commitment: 'c1', nullifier: nf, status: 'spent', spent: true };
  const largerDup = { owner: OWNER, value: 500, commitment: 'c2', nullifier: nf, status: 'shadowed', spent: true };
  const scanned = [spentFirst, largerDup];

  assert.equal(isSpendableNote(spentFirst), false);
  assert.equal(isSpendableNote(largerDup), false);
  assert.deepEqual(filterSpendableDisplayNotes(scanned), []);
  assert.equal(pickSpendableNote(scanned, [largerDup], OWNER), null);
  assert.equal(pickReceivedNote(scanned, OWNER), null);

  // Even if passed directly to the received banner gate, a shadowed note never produces a message.
  const seen = new Set();
  assert.equal(receivedBannerAmount({ value: 500, commitment: 'c2', status: 'shadowed', spent: true }, 1, seen), null);
  assert.equal(receivedBannerAmount({ value: 0 }, 1, seen), null);

  const warn = formatDuplicateNullifierWarning([
    {
      commitment: 'c2',
      value: 500,
      asset: 77,
      reason: 'already_spent_on_chain',
      shadowed: true,
      message: 'Duplicate-nullifier note ignored: shares a nullifier with an already spent note and can never be spent.',
    },
  ]);
  assert.match(warn, /Duplicate-nullifier/);
});

test('(2) two unspent notes with same nullifier and different values: only larger counted and picked, smaller shadowed', () => {
  const nf = '22'.repeat(32);
  const large = { owner: OWNER, value: 700, commitment: 'c_large', nullifier: nf, status: 'unspent', spent: false };
  const small = { owner: OWNER, value: 250, commitment: 'c_small', nullifier: nf, status: 'shadowed', spent: true };
  const scanned = [large, small];

  const disp = filterSpendableDisplayNotes(scanned);
  assert.equal(disp.length, 1);
  assert.equal(disp[0].value, 700);

  const picked = pickSpendableNote(scanned, [small], OWNER);
  assert.equal(picked.commitment, 'c_large');
  assert.equal(picked.value, 700);

  const rec = pickReceivedNote(scanned, OWNER);
  assert.equal(rec.commitment, 'c_large');
  assert.equal(receivedBannerAmount({ value: rec.value, commitment: rec.commitment, status: rec.status }, 1, new Set()), 700);
});

test('(3) two notes with same nullifier and SAME value: counted once, duplicate shadowed', () => {
  const nf = '33'.repeat(32);
  const first = { owner: OWNER, value: 400, commitment: 'c_same', nullifier: nf, status: 'unspent', spent: false };
  const dup = { owner: OWNER, value: 400, commitment: 'c_same', nullifier: nf, status: 'shadowed', spent: true };
  const scanned = [first, dup];

  const disp = filterSpendableDisplayNotes(scanned);
  assert.equal(disp.length, 1);
  assert.equal(disp[0].value, 400);

  const spendable = filterSpendableNotes(scanned, [first], OWNER);
  assert.equal(spendable.length, 1);
  assert.equal(spendable[0].value, 400);
  assert.equal(pickReceivedNote(scanned, OWNER).value, 400);
});

test('(4) shadowed note is never offered to payment builder, including when smaller arrives first and larger second', () => {
  const nf = '44'.repeat(32);
  const smallFirst = { owner: OWNER, value: 150, commitment: 'c_small_first', nullifier: nf, status: 'shadowed', spent: true };
  const largeSecond = { owner: OWNER, value: 900, commitment: 'c_large_second', nullifier: nf, status: 'unspent', spent: false };
  // Suppose smallFirst was previously in held() before largeSecond arrived!
  const staleHeld = [{ owner: OWNER, value: 150, commitment: 'c_small_first' }];
  const scanned = [smallFirst, largeSecond];

  const spendable = filterSpendableNotes(scanned, staleHeld, OWNER);
  assert.equal(spendable.length, 1);
  assert.equal(spendable[0].commitment, 'c_large_second');
  assert.equal(pickSpendableNote(scanned, staleHeld, OWNER).commitment, 'c_large_second');

  // Also test raw un-pre-classified duplicate-nullifier notes in held() + scanned:
  const rawSmall = { owner: OWNER, value: 150, commitment: 'raw1', nullifier: nf, status: 'unspent', spent: false };
  const rawLarge = { owner: OWNER, value: 900, commitment: 'raw2', nullifier: nf, status: 'unspent', spent: false };
  const grouped = filterSpendableNotes([rawSmall, rawLarge], [], OWNER);
  assert.equal(grouped.length, 1);
  assert.equal(grouped[0].commitment, 'raw2');
});

test('(5) warning text formatted for single and multiple duplicate-nullifier warnings', () => {
  assert.equal(formatDuplicateNullifierWarning([]), '');
  assert.equal(formatDuplicateNullifierWarning(undefined), '');
  const one = formatDuplicateNullifierWarning([{ message: 'Duplicate-nullifier note detected' }]);
  assert.match(one, /Duplicate-nullifier/);
  const two = formatDuplicateNullifierWarning([{ message: 'a' }, { message: 'b' }]);
  assert.match(two, /2 duplicate-nullifier notes/);
});

test('(6) ordinary notes with distinct nullifiers are unaffected', () => {
  const n1 = { owner: OWNER, value: 100, commitment: 'c1', nullifier: '51'.repeat(32), status: 'unspent', spent: false };
  const n2 = { owner: OWNER, value: 250, commitment: 'c2', nullifier: '52'.repeat(32), status: 'unspent', spent: false };
  const n3 = { owner: OWNER, value: 50, commitment: 'c3', nullifier: '53'.repeat(32), status: 'spent', spent: true };
  const scanned = [n1, n2, n3];

  const disp = filterSpendableDisplayNotes(scanned);
  assert.equal(disp.length, 2);
  assert.equal(disp.reduce((a, n) => a + n.value, 0), 350);

  const spendable = filterSpendableNotes(scanned, [], OWNER);
  assert.equal(spendable.length, 2);
  assert.equal(spendable[0].commitment, 'c2');
  assert.equal(spendable[1].commitment, 'c1');
  assert.equal(pickSpendableNote(scanned, [], OWNER).commitment, 'c2');
  assert.equal(pickReceivedNote(scanned, OWNER).commitment, 'c2');
  assert.equal(receivedBannerAmount({ value: 250, commitment: 'c2', status: 'unspent' }, 1, new Set()), 250);
  assert.equal(formatDuplicateNullifierWarning([]), '');
});

// Devnet rehearsal 9 Dec 2026 (shield 0.100, send 0.050, send again): a held note (built by the
// page: key, owner, salt, value; no commitment or nullifier) and its scanned copy (with both) must
// be one note. Before the fix the held note survived the first send and was re-spent
// (NullifierAlreadyConsumed). Mirrors flow-worker.js: pick -> send -> spendHeld -> rescan.
test('(7) shield -> send -> send: the held note and its scanned copy are one note; never re-spent', () => {
  const KEY = 'kk'.repeat(32);
  const salt = (c) => c.repeat(32);
  const heldForm = (s, value) => ({ key: KEY, owner: OWNER, salt: s, value });
  const scannedForm = (s, value, cm, nf, status) => ({ owner: OWNER, salt: s, value, commitment: cm, nullifier: nf, status, spent: status === 'spent' });

  // Shield 100: held gets the page-built note.
  let held = [heldForm(salt('a1'), 100)];
  // Scan: the Pool returns the same note with commitment and nullifier.
  let scanned = [scannedForm(salt('a1'), 100, 'cmA', 'nfA', 'unspent')];
  let pick = filterSpendableNotes(scanned, held, OWNER);
  assert.equal(pick.length, 1, 'held note and its scanned copy count once');
  assert.equal(pick[0].commitment, 'cmA');

  // Send 50 (+ fee 1): the scanned copy is spent; change 49 is held.
  held = heldAfterSpend(held, pick[0], heldForm(salt('b2'), 49));
  assert.deepEqual(held.map((n) => n.value), [49], 'the spent note left the held list');

  // Rescan after the send: input marked spent, change visible.
  scanned = [scannedForm(salt('a1'), 100, 'cmA', 'nfA', 'spent'), scannedForm(salt('b2'), 49, 'cmB', 'nfB', 'unspent')];
  pick = filterSpendableNotes(scanned, held, OWNER);
  assert.deepEqual(pick.map((n) => n.commitment), ['cmB'], 'second send spends the change, not the 100 note');

  // Even with a stale held list that still has the 100 note, the spent scanned copy evicts it.
  pick = filterSpendableNotes(scanned, [heldForm(salt('a1'), 100), ...held], OWNER);
  assert.deepEqual(pick.map((n) => n.commitment), ['cmB']);

  // Second send, then a third pick: nothing left beyond the new change.
  held = heldAfterSpend(held, pick[0], heldForm(salt('c3'), 20));
  assert.deepEqual(held.map((n) => n.value), [20]);
  // Before a rescan the new change is offered from the held list alone.
  pick = filterSpendableNotes(scanned.map((n) => (n.commitment === 'cmB' ? { ...n, status: 'spent', spent: true } : n)), held, OWNER);
  assert.deepEqual(pick.map((n) => n.value), [20]);
});

// Finding F1 of the multi-note completeness job (10 Dec 2026): two equal public withdrawals from two
// notes reused one stored change note (same salt, same nullifier), so one change of 90 could never
// be spent. Mirrors flow-worker.js: withdrawChangeFor -> prove/settle -> settleWithdrawChange.
test('(8) shield 100 twice, withdraw 10 from each: two change notes with different salts', async () => {
  const { withdrawChangeFor, settleWithdrawChange, storedWithdrawChanges } = await import('data:text/javascript;base64,' + fs.readFileSync(new URL('../web/dupnf.js', import.meta.url)).toString('base64'));
  const mem = new Map();
  const bridge = { load: (k) => (mem.has(k) ? structuredClone(mem.get(k)) : null), store: (k, v) => mem.set(k, structuredClone(v)) };
  const KEY = 'pass9-run-pool';
  let n = 0;
  const fresh = (value) => () => ({ key: 'kk', owner: OWNER, salt: `salt${++n}`, value });
  const noteA = { owner: OWNER, salt: 'a1', value: 100, commitment: 'cmA' };
  const noteB = { owner: OWNER, salt: 'b2', value: 100, commitment: 'cmB' };

  // A change stored by the pre-fix page must not be handed to a new withdrawal.
  bridge.store(KEY + '-withdraw-change', { key: 'kk', owner: OWNER, salt: 'legacy', value: 90 });

  const c1 = withdrawChangeFor(bridge, KEY, noteA, 90, fresh(90));
  // A retry of the same withdrawal (same input, same value) reuses its change.
  assert.equal(withdrawChangeFor(bridge, KEY, noteA, 90, fresh(90)).salt, c1.salt);
  // A retry with another amount gets a new change.
  const c1b = withdrawChangeFor(bridge, KEY, noteA, 80, fresh(80));
  assert.notEqual(c1b.salt, c1.salt);
  const c1c = withdrawChangeFor(bridge, KEY, noteA, 90, fresh(90));
  settleWithdrawChange(bridge, KEY, noteA);

  // The second withdrawal, from the other note, with the same change value.
  const c2 = withdrawChangeFor(bridge, KEY, noteB, 90, fresh(90));
  for (const c of [c1, c1c]) assert.notEqual(c2.salt, c.salt, 'equal withdrawals from two notes never share a change salt');
  assert.notEqual(c2.salt, 'legacy');

  // Before settlement the scan still sees the pending change and the legacy slot; after it, only the legacy slot.
  assert.deepEqual(storedWithdrawChanges(bridge, KEY).map((c) => c.salt).sort(), [c2.salt, 'legacy'].sort());
  settleWithdrawChange(bridge, KEY, noteB);
  assert.deepEqual(storedWithdrawChanges(bridge, KEY).map((c) => c.salt), ['legacy']);

  // The held form and the scanned form of one input note share the stored change.
  const heldA = { key: 'kk', owner: OWNER, salt: 'a1', value: 100 };
  const c3 = withdrawChangeFor(bridge, KEY, heldA, 50, fresh(50));
  assert.equal(withdrawChangeFor(bridge, KEY, noteA, 50, fresh(50)).salt, c3.salt);
});
