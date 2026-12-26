// Shared wallet-side duplicate-nullifier ("Faerie Gold") filter for every
// balance, payment-selection, and "received" banner surface in the page.

export const noteId = n => n?.commitment ?? JSON.stringify(n);

/**
 * Identity that is the same for a note the wallet built itself (held: key, owner, salt, value;
 * no commitment or nullifier) and the copy of that note a Pool scan returns (with commitment and
 * nullifier). Owner, salt and value fix the note; notes without them fall back to `noteId`.
 */
export const noteKey = n =>
 n && n.owner && n.salt && n.value !== undefined
  ? `os:${String(n.owner).toLowerCase()}:${String(n.salt).toLowerCase()}:${n.value}`
  : noteId(n);

/**
 * The change note of a public withdrawal, kept per input note under `key-withdraw-changes`.
 * A retry of the same withdrawal (same input note, same change value) gets the stored change
 * back; a withdrawal from another note always gets a fresh change with a fresh salt. Before
 * 10 Dec 2026 one change was stored per pool and reused whenever the change VALUE matched, so
 * two equal withdrawals from two notes made two change notes with one salt, one nullifier.
 */
export function withdrawChangeFor(bridge, key, input, value, fresh) {
 const all = bridge.load(key + '-withdraw-changes') || {};
 const k = noteKey(input);
 let change = all[k];
 if (!change || change.value !== value) {
  change = fresh();
  bridge.store(key + '-withdraw-changes', { ...all, [k]: change });
 }
 return change;
}

/** Forget the stored change of a withdrawal whose settlement is confirmed. */
export function settleWithdrawChange(bridge, key, input) {
 const all = { ...(bridge.load(key + '-withdraw-changes') || {}) };
 delete all[noteKey(input)];
 bridge.store(key + '-withdraw-changes', all);
}

/** Every stored withdrawal change (including the pre-fix single slot), for the balance scan. */
export function storedWithdrawChanges(bridge, key) {
 return [bridge.load(key + '-withdraw-change'), ...Object.values(bridge.load(key + '-withdraw-changes') || {})].filter(Boolean);
}

/** The held list after a send: the spent note removed (held or scanned form), the change added. */
export function heldAfterSpend(held, spent, change) {
 const k = noteKey(spent), id = noteId(spent);
 return [
  ...(held || []).filter(n => noteKey(n) !== k && noteId(n) !== id),
  ...(change && change.value > 0 ? [change] : []),
 ];
}

/** True iff `n` is a positive-value, spendable (unspent, non-shadowed) note. */
export function isSpendableNote(n) {
 if (!n || !(n.value > 0)) return false;
 if (n.spent) return false;
 if (n.status !== undefined && n.status !== 'unspent') return false;
 return true;
}

/**
 * Filter a display note list (`balance.notes`) to spendable group maxima.
 * Shadowed and spent notes are always excluded.
 */
export function filterSpendableDisplayNotes(notes) {
 return (notes || []).filter(isSpendableNote);
}

/**
 * Combine the latest scanned private notes and locally held notes for `owner`,
 * applying the exact duplicate-nullifier rule:
 * - Any nullifier marked `spent` on chain contributes zero notes.
 * - Any note marked `shadowed` is never returned.
 * - Remaining notes sharing a nullifier keep ONLY the maximum value (earliest on tie).
 * Returns spendable notes sorted descending by value.
 */
export function filterSpendableNotes(scanned, heldNotes, owner) {
 // `owner` is one owner key (single-address account) or a predicate over owner keys (key tree,
 // where every scanned note already resolved to the wallet and held notes are its own deposits).
 const isMine = typeof owner === 'function' ? owner : o => o === owner;
 const ownedScanned = (scanned || []).filter(n => n && isMine(n.owner) && n.value > 0);
 const spentNullifiers = new Set(
  ownedScanned.filter(n => n.status === 'spent' && n.nullifier).map(n => n.nullifier)
 );
 const spentCommitments = new Set(
  ownedScanned
   .filter(n => n.status === 'spent' || (n.status === undefined && n.spent))
   .map(noteKey)
 );
 const unspentScanned = ownedScanned.filter(isSpendableNote);
 const unspentCommitments = new Set(unspentScanned.map(noteKey));
 // A commitment that appears ONLY as shadowed in `scanned` (not also as the unspent winner of a
 // same-value duplicate) must be evicted from `heldNotes` too.
 const shadowedOnlyCommitments = new Set(
  ownedScanned
   .filter(n => n.status === 'shadowed' && !unspentCommitments.has(noteKey(n)))
   .map(noteKey)
 );

 const candidates = [];
 const seenUnspentCommitments = new Set();
 for (const n of unspentScanned) {
  if (n.nullifier && spentNullifiers.has(n.nullifier)) continue;
  candidates.push(n);
  seenUnspentCommitments.add(noteKey(n));
 }
 // Held notes are matched to their scanned copies by `noteKey`: a held note has no commitment.
 for (const h of heldNotes || []) {
  if (!h || !isMine(h.owner) || !(h.value > 0)) continue;
  if (h.status === 'spent' || h.status === 'shadowed' || h.spent) continue;
  const id = noteKey(h);
  if (spentCommitments.has(id) || shadowedOnlyCommitments.has(id)) continue;
  if (h.nullifier && spentNullifiers.has(h.nullifier)) continue;
  if (seenUnspentCommitments.has(id)) continue;
  candidates.push(h);
 }

 // Group by nullifier (falling back to commitment only for legacy held notes without nullifier)
 // and retain only the maximum value in each group (earliest on tie).
 const groups = new Map();
 for (const n of candidates) {
  const key = n.nullifier ? `nf:${n.nullifier}` : `cm:${noteId(n)}`;
  const prev = groups.get(key);
  if (!prev || n.value > prev.value) groups.set(key, n);
 }
 return [...groups.values()].sort((a, b) => b.value - a.value);
}

/** Pick the largest spendable note for the payment builder, or null if none. */
export function pickSpendableNote(scanned, heldNotes, owner) {
 return filterSpendableNotes(scanned, heldNotes, owner)[0] || null;
}

/** Pick the largest spendable received note from a complete scan, or null if none. */
export function pickReceivedNote(balancePrivate, owner) {
 return filterSpendableNotes(balancePrivate, [], owner)[0] || null;
}

/**
 * Decide whether a scan result may produce a "You received ..." banner.
 * Shadowed and spent notes NEVER produce a received message.
 */
export function receivedBannerAmount(data, profileIdx, seenSet) {
 if (!(profileIdx > 0) || !data) return null;
 if (!(data.value > 0)) return null;
 if (data.spent === true) return null;
 if (data.status === 'shadowed' || data.status === 'spent') return null;
 const key = data.commitment || data.value;
 if (seenSet && seenSet.has(key)) return null;
 if (seenSet) seenSet.add(key);
 return data.value;
}

/**
 * Format a plain-language warning banner when any duplicate-nullifier warning is present.
 * Returns empty string when there are no warnings.
 */
export function formatDuplicateNullifierWarning(warnings) {
 if (!Array.isArray(warnings) || warnings.length === 0) return '';
 if (warnings.length === 1) {
  return (
   warnings[0]?.message ||
   'Warning: ignored a duplicate-nullifier note (shares a nullifier with another note and can never be spent).'
  );
 }
 return `Warning: ${warnings.length} duplicate-nullifier notes detected (notes sharing a nullifier with another note or an already spent note are shadowed and can never be spent).`;
}
