// Payment splitting of the browser wallet (client R13).
//
// When no single spendable note covers amount + fee but the spendable notes together do, the payment
// is made as k ordinary one-input payments, each with its own proof, transaction and relayer fee.
// Each part spends a different existing note, so no part waits for the change of another. The
// selection rule is the one of the command-line wallet (docs/v2-128/cli-wallet/src/main.rs):
//   1. k is the least number of notes whose payable values (value - fee, only notes with value > fee)
//      add up to at least the amount.
//   2. The k notes are drawn one after another, each uniformly at random from the notes that still
//      allow the payment to be completed in k parts. The draw uses crypto.getRandomValues only.
//   3. The last note drawn pays the remainder and keeps the change; every other part pays
//      value - fee, so it leaves no change.
//   4. Parts run in descending order of amount.

export const PART_STATES = ['planned', 'submitted', 'settled'];

export const payableValue = (value, fee) => (value > fee ? value - fee : 0);

/** Sum of what the notes can pay when every one of them is spent in its own payment. */
export function maxPayable(values, fee) {
 let t = 0;
 for (const v of values) t += payableValue(v, fee);
 return t;
}

/** Uniform integer in [0, n) from the CSPRNG, by rejection sampling on 32-bit words. */
export function secureBelow(n) {
 if (!Number.isInteger(n) || n < 1 || n > 0x100000000) throw Error('range');
 const limit = 0x100000000 - (0x100000000 % n);
 const w = new Uint32Array(1);
 for (;;) {
  globalThis.crypto.getRandomValues(w);
  if (w[0] < limit) return w[0] % n;
 }
}

/** Least number of notes that can pay `amount`, or 0 when all of them together cannot. */
export function partCount(values, amount, fee) {
 const caps = values.map(v => payableValue(v, fee)).filter(c => c > 0).sort((a, b) => b - a);
 let acc = 0;
 for (let k = 0; k < caps.length; k++) {
  acc += caps[k];
  if (acc >= amount) return k + 1;
 }
 return 0;
}

/**
 * Plan the parts. `notes` are {id, value}. Returns null when the notes cannot pay `amount`;
 * otherwise {amount, fee, total_fees, parts:[{note, value, amount}]} with the parts in the order
 * they are sent. `randomBelow(n)` must be uniform on [0, n).
 */
export function planSplit({notes, amount, fee, randomBelow = secureBelow}) {
 if (!Number.isSafeInteger(amount) || amount < 1 || !Number.isSafeInteger(fee) || fee < 0) return null;
 const usable = notes.filter(n => n.value > fee);
 const k = partCount(usable.map(n => n.value), amount, fee);
 if (k === 0) return null;
 const cap = n => n.value - fee;
 const free = usable.slice();
 const chosen = [];
 let need = amount;
 let remainder = 0;
 for (let j = 0; j < k; j++) {
  const slots = k - j - 1;
  const cands = [];
  for (let pos = 0; pos < free.length; pos++) {
   const others = free.filter((_, p) => p !== pos).map(cap).sort((a, b) => b - a);
   let rest = 0;
   for (let s = 0; s < slots && s < others.length; s++) rest += others[s];
   if (cap(free[pos]) + rest >= need) cands.push(pos);
  }
  if (!cands.length) throw Error('internal: no candidate note');
  const pos = cands[randomBelow(cands.length)];
  const note = free.splice(pos, 1)[0];
  if (j + 1 === k) remainder = need;
  need = Math.max(0, need - cap(note));
  chosen.push(note);
 }
 if (remainder < 1 || remainder > cap(chosen[k - 1])) throw Error('internal: bad remainder');
 const parts = chosen.map((n, j) => ({note: n.id, value: n.value, amount: j + 1 === k ? remainder : cap(n)}));
 parts.sort((a, b) => b.amount - a.amount);
 return {amount, fee, total_fees: fee * k, parts};
}

/** A new journal from an approved plan; `to` names the payee in words for the report. */
export function newJournal({id, kind, to, plan}) {
 return {
  id, kind, to, amount: plan.amount, fee: plan.fee,
  parts: plan.parts.map(p => ({note: p.note, value: p.value, amount: p.amount, state: 'planned'})),
 };
}

export const remainingAmount = j => j.parts.filter(p => p.state !== 'settled').reduce((a, p) => a + p.amount, 0);
export const settledParts = j => j.parts.flatMap((p, i) => (p.state === 'settled' ? [i + 1] : []));
export const unknownParts = j => j.parts.flatMap((p, i) => (p.state === 'submitted' ? [i + 1] : []));

/** What the page may show: no note identifiers. */
export function journalView(j) {
 const left = j.parts.filter(p => p.state !== 'settled').length;
 return {
  id: j.id, kind: j.kind, to: j.to, amount: j.amount, fee: j.fee,
  parts: j.parts.map((p, i) => ({part: i + 1, amount: p.amount, fee: j.fee, state: p.state})),
  total_fees: j.fee * left,
  remaining_amount: remainingAmount(j),
 };
}

/** A journal whose parts are all settled is finished. */
export const journalDone = j => j.parts.every(p => p.state === 'settled');

// ---- Journal transitions (pure; the worker stores the journal in the encrypted secret store) ----

/** Throws unless part `index` may be sent now with this amount and fee. */
export function checkPart(j, index, amount, fee) {
 const p = j.parts[index];
 if (!p || p.state === 'settled') throw Error('split part already settled');
 if (j.parts.slice(0, index).some(q => q.state !== 'settled')) throw Error('an earlier split part is not settled');
 if (amount !== p.amount || fee !== j.fee) throw Error('the split part or the relayer fee changed; nothing was sent');
 return p;
}

/** The part may have reached the relayer from now on. */
export function markSubmitted(j, index) { j.parts[index].state = 'submitted'; return j; }

/** The part settled. */
export function markSettled(j, index) { j.parts[index].state = 'settled'; return j; }

/**
 * After a failed attempt: a part that failed before anything reached the relayer (no pending-spend
 * record remains) goes back to planned; a part whose outcome is unknown stays submitted.
 */
export function revertSubmitted(j, index, hasPendingSpend) {
 const p = j.parts[index];
 if (p && p.state === 'submitted' && !hasPendingSpend) p.state = 'planned';
 return j;
}

/**
 * After a reload or a crash: parts whose input note is spent on chain are settled, and a submitted part
 * with no pending-spend record never left the device, so it is planned again. Nothing is sent.
 */
export function reconcile(j, {spentNotes, hasPendingSpend}) {
 for (const p of j.parts) if (p.state !== 'settled' && spentNotes.has(p.note)) p.state = 'settled';
 if (!hasPendingSpend) for (const p of j.parts) if (p.state === 'submitted') p.state = 'planned';
 return j;
}
