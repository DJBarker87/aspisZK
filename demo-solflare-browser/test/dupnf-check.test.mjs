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
