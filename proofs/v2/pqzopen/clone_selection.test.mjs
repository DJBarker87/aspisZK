// node --test docs/v2-128/pqzopen/clone_selection.test.mjs
// Two browser profiles holding the same account choose notes with the wallet's own selection code
// (v2-browser-wallet/web/dupnf.js, imported unmodified). Chain state is a plain object here: a note is
// spent when its nullifier is in `spentOnChain`, as the B1 marker scan reports it.
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';

const src = fs.readFileSync(new URL('../../../v2-browser-wallet/web/dupnf.js', import.meta.url));
const {pickSpendableNote, heldAfterSpend, filterSpendableNotes, noteKey} =
  await import('data:text/javascript;base64,' + src.toString('base64'));

const OWNER = 'aa'.repeat(40);
const note = (tag, value) => ({owner: OWNER, value, commitment: tag.repeat(40).slice(0, 80), nullifier: ('n' + tag).repeat(40).slice(0, 80),
  salt: ('5' + tag).repeat(40).slice(0, 80), status: 'unspent'});
const N1 = note('1', 100), N2 = note('2', 30);
const change = (parent, value) => ({owner: OWNER, value, commitment: ('c' + parent.commitment).slice(0, 80), nullifier: ('m' + parent.nullifier).slice(0, 80),
  salt: ('6' + parent.salt).slice(0, 80), status: 'unspent'});

// What a profile's pick() sees: its cached scan (`balance-private`) and its local held list.
const view = (scanned, held = []) => ({scanned, held});
const pick = v => pickSpendableNote(v.scanned, v.held, OWNER);
// Rescan result after chain events: spent notes are marked, new notes appear.
const rescan = (notes, spent) => notes.map(n => spent.has(n.nullifier) ? {...n, status: 'spent', spent: true} : n);

test('both clones with the same cache pick the same note, hence the same nullifier', () => {
  const a = view([N1, N2]), b = view([N1, N2]);
  assert.equal(pick(a).nullifier, N1.nullifier);
  assert.equal(pick(b).nullifier, N1.nullifier);
});

test('a stale clone keeps picking the note the other clone already spent; a rescan moves it to the change', () => {
  const C = change(N1, 55);
  const spent = new Set([N1.nullifier]);
  // Clone A paid 40 (+fee 5) from N1 and now holds C.
  const aHeld = heldAfterSpend([], N1, C);
  const a = view(rescan([N1, N2, C], spent), aHeld);
  assert.equal(pick(a).commitment, C.commitment);
  // Clone B was connected before A paid: its cache is unchanged.
  const b = view([N1, N2]);
  assert.equal(pick(b).nullifier, N1.nullifier, 'stale clone selects the already-spent note: the pool rejects it');
  // After B rescans it selects the change note (value 55 > 30).
  const b2 = view(rescan([N1, N2, C], spent), []);
  assert.equal(pick(b2).commitment, C.commitment);
});

test('a clone that has not yet seen a larger note pays from a smaller one: two approved payments, two notes', () => {
  const big = note('3', 500);
  const a = view([N1, N2, big]), b = view([N1, N2]);
  assert.equal(pick(a).commitment, big.commitment);
  assert.equal(pick(b).commitment, N1.commitment);
  assert.notEqual(pick(a).nullifier, pick(b).nullifier, 'both payments can settle');
});

test('after an outcome-unknown error the next scan hides the spent note and offers the change note', () => {
  // flow-worker.js refreshes the balance after an error (line 325); the held list still holds N1.
  const C = change(N1, 55);
  const spent = new Set([N1.nullifier]);
  const heldStillHasInput = [N1];
  const v = view(rescan([N1, N2, C], spent), heldStillHasInput);
  const chosen = pick(v);
  assert.equal(chosen.commitment, C.commitment, 'a second click would pay again from the change note');
  assert.ok(!filterSpendableNotes(v.scanned, v.held, OWNER).some(n => noteKey(n) === noteKey(N1)));
});
