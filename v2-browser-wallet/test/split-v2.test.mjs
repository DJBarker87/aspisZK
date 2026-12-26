// node --test test/split-v2.test.mjs : payment splitting of the browser wallet (client R13).
import test from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import {
 planSplit, partCount, maxPayable, secureBelow, newJournal, journalView, remainingAmount, settledParts, unknownParts,
 journalDone, checkPart, markSubmitted, markSettled, revertSubmitted, reconcile,
} from '../web/split.js';

const read = name => fs.readFileSync(new URL(name, import.meta.url), 'utf8');
const notes = vals => vals.map((value, i) => ({id: `cm${i}`, value}));

// Small deterministic generator for the property tests (the planner takes the source of randomness as a parameter).
function lcg(seed) {
 let s = BigInt(seed);
 return n => {
  s = (s * 6364136223846793005n + 1442695040888963407n) & 0xffffffffffffffffn;
  return Number((s >> 33n) % BigInt(n));
 };
}

function check(vals, amount, fee, seed) {
 const plan = planSplit({notes: notes(vals), amount, fee, randomBelow: lcg(seed)});
 if (!plan) return null;
 const seen = new Set();
 let total = 0, withChange = 0;
 for (const p of plan.parts) {
  assert.ok(!seen.has(p.note), 'a note is used twice');
  seen.add(p.note);
  assert.ok(p.amount >= 1 && p.amount + fee <= p.value, 'part does not fit its note');
  total += p.amount;
  if (p.amount + fee < p.value) withChange++;
 }
 assert.equal(total, amount);
 assert.ok(withChange <= 1, 'more than one part keeps change');
 for (let i = 1; i < plan.parts.length; i++) assert.ok(plan.parts[i - 1].amount >= plan.parts[i].amount, 'not in descending order');
 assert.equal(plan.total_fees, fee * plan.parts.length);
 return plan;
}

test('two- and three-part plans use the least number of notes, at fee 0 and fee 37', () => {
 for (const fee of [0, 37]) for (let seed = 1; seed <= 50; seed++) {
  assert.equal(check([500, 400, 300], 700, fee, seed).parts.length, 2);
  assert.equal(check([300, 300, 300, 100], 800, fee, seed).parts.length, fee === 0 ? 3 : 4);
  // three notes of 200 cover 500 at fee 0; at fee 37 they pay 489, so the plan needs a fourth note
  if (fee === 0) assert.equal(check([200, 200, 200], 500, fee, seed).parts.length, 3);
  else { assert.equal(check([200, 200, 200], 500, fee, seed), null); assert.equal(check([200, 200, 200, 200], 500, fee, seed).parts.length, 4); }
 }
});

test('a plan exists exactly when the payable values add up', () => {
 assert.equal(check([10, 10], 21, 0, 1), null);
 assert.ok(check([10, 10], 20, 0, 1));
 assert.equal(check([10, 10], 20, 5, 1), null);
 assert.ok(check([10, 10], 10, 5, 1));
 assert.equal(check([5, 5, 5], 1, 5, 1), null);
 assert.equal(check([], 1, 0, 1), null);
 assert.equal(maxPayable([10, 10, 5], 5), 10);
 assert.equal(partCount([300, 300, 300], 700, 0), 3);
 assert.equal(partCount([300, 300, 300], 1000, 0), 0);
 assert.equal(planSplit({notes: notes([10]), amount: 0, fee: 0}), null);
});

test('random cases keep the invariants and the minimal part count', () => {
 const r = lcg(7);
 for (let c = 0; c < 400; c++) {
  const n = 1 + r(6), vals = Array.from({length: n}, () => 1 + r(1000)), fee = [0, 1, 37][r(3)], amount = 1 + r(3000);
  const caps = vals.filter(v => v > fee).map(v => v - fee).sort((a, b) => b - a);
  let acc = 0, k = 0;
  for (const x of caps) { acc += x; k++; if (acc >= amount) break; }
  const plan = check(vals, amount, fee, r(1e6));
  if (plan) { assert.ok(acc >= amount); assert.equal(plan.parts.length, k); } else assert.ok(acc < amount);
 }
});

test('every feasible note is used with positive probability (uniform choice among feasible notes)', () => {
 const used = new Set(), r = lcg(11);
 for (let i = 0; i < 200; i++) for (const p of planSplit({notes: notes([60, 60, 60, 60]), amount: 100, fee: 0, randomBelow: lcg(r(1e6))}).parts) used.add(p.note);
 assert.equal(used.size, 4);
 // the CSPRNG source is in range
 for (const n of [1, 2, 3, 7, 1000]) for (let i = 0; i < 50; i++) { const v = secureBelow(n); assert.ok(v >= 0 && v < n); }
 assert.throws(() => secureBelow(0));
});

test('the journal view shows amounts and fees and no note identifiers', () => {
 const plan = check([400, 400], 600, 37, 3);
 const j = newJournal({id: 'abc', kind: 'payment', to: 'Wallet 2', plan});
 const v = journalView(j);
 assert.deepEqual(v.parts.map(p => p.amount), plan.parts.map(p => p.amount));
 assert.equal(v.total_fees, 74);
 assert.equal(v.remaining_amount, 600);
 assert.ok(!JSON.stringify(v).includes('cm0') && !JSON.stringify(v).includes('cm1'));
});

test('mid-plan failure: part 1 settles, part 2 fails before sending, the plan stops with the remaining amount and resumes', () => {
 const plan = check([200, 200, 200], 500, 0, 5);
 const j = newJournal({id: 'p1', kind: 'payment', to: 'x', plan});
 // part 1
 checkPart(j, 0, plan.parts[0].amount, 0); markSubmitted(j, 0); markSettled(j, 0);
 // part 2 fails before anything reaches the relayer (no pending-spend record remains)
 checkPart(j, 1, plan.parts[1].amount, 0); markSubmitted(j, 1); revertSubmitted(j, 1, false);
 assert.deepEqual(j.parts.map(p => p.state), ['settled', 'planned', 'planned']);
 assert.deepEqual(settledParts(j), [1]);
 assert.equal(remainingAmount(j), 500 - plan.parts[0].amount);
 // nothing skips ahead: part 3 may not be sent while part 2 is unsettled
 assert.throws(() => checkPart(j, 2, plan.parts[2].amount, 0), /earlier split part/);
 // resume: part 2 and 3 are sent in order
 for (const i of [1, 2]) { checkPart(j, i, plan.parts[i].amount, 0); markSubmitted(j, i); markSettled(j, i); }
 assert.ok(journalDone(j));
 assert.equal(remainingAmount(j), 0);
});

test('a settled part cannot be sent again, and a changed amount or fee is refused', () => {
 const plan = check([400, 400], 600, 37, 9);
 const j = newJournal({id: 'p2', kind: 'withdrawal', to: 'x', plan});
 checkPart(j, 0, plan.parts[0].amount, 37); markSubmitted(j, 0); markSettled(j, 0);
 assert.throws(() => checkPart(j, 0, plan.parts[0].amount, 37), /already settled/);
 assert.throws(() => checkPart(j, 1, plan.parts[1].amount + 1, 37), /changed/);
 assert.throws(() => checkPart(j, 1, plan.parts[1].amount, 0), /changed/);
});

test('crash recovery: an unknown outcome stays blocked, a part that never left the device is planned again, a spent note is settled', () => {
 const plan = check([200, 200, 200], 500, 0, 13);
 const j = newJournal({id: 'p3', kind: 'payment', to: 'x', plan});
 checkPart(j, 0, plan.parts[0].amount, 0); markSubmitted(j, 0); markSettled(j, 0);
 checkPart(j, 1, plan.parts[1].amount, 0); markSubmitted(j, 1);
 // crash with the pending-spend record present and the note not yet seen spent: unknown, stays submitted
 reconcile(j, {spentNotes: new Set(), hasPendingSpend: true});
 assert.deepEqual(j.parts.map(p => p.state), ['settled', 'submitted', 'planned']);
 assert.deepEqual(unknownParts(j), [2]);
 // a later scan shows the note of part 2 spent: it settled
 reconcile(j, {spentNotes: new Set([plan.parts[1].note]), hasPendingSpend: true});
 assert.deepEqual(j.parts.map(p => p.state), ['settled', 'settled', 'planned']);
 // crash between the journal write and the pending-spend write: nothing was sent, so the part is planned again
 checkPart(j, 2, plan.parts[2].amount, 0); markSubmitted(j, 2);
 reconcile(j, {spentNotes: new Set(), hasPendingSpend: false});
 assert.equal(j.parts[2].state, 'planned');
 // a definite refusal clears the pending record: revert, not unknown
 markSubmitted(j, 2); revertSubmitted(j, 2, false);
 assert.equal(j.parts[2].state, 'planned');
 // an unknown outcome keeps the part submitted
 markSubmitted(j, 2); revertSubmitted(j, 2, true);
 assert.equal(j.parts[2].state, 'submitted');
});

test('wiring: the plan step sends nothing, parts run one at a time, the first failure stops the plan and nothing is resent', () => {
 const worker = read('../web/flow-worker.js'), page = read('../web/page.js');
 // plan step: reads and proposes, no relayer submission in its branch
 const planBranch = worker.slice(worker.indexOf("else if(data.step==='plan')"), worker.indexOf("else if(data.step==='split-status')"));
 assert.ok(planBranch.includes('planSplit(') && planBranch.includes('SPLIT_PROPOSED'));
 assert.ok(!planBranch.includes('submit/async') && !planBranch.includes('pending-spend'), 'the plan step must not send');
 assert.match(planBranch, /await guardPending\(\)/);
 // each part goes through the existing unknown-outcome guard before its note is chosen
 assert.match(worker, /await guardPending\(\);\n\s+startSplitPart\(\);/);
 assert.match(worker, /if\(own\)\{await guardPending\(\);startSplitPart\(\);\}/);
 // the journal is marked submitted before the pending-spend record, and revert runs on failure
 assert.ok(worker.indexOf('markSubmitted(journal,data.split.index)') < worker.indexOf("secretBridge.store(skey+'-pending-spend',pendingRec)"));
 assert.match(worker, /catch\(error\)\{try\{revertSplitPart\(\);\}catch\{\}outcome=\{error:/);
 // page: the loop breaks at the first part that did not settle
 const loop = page.slice(page.indexOf('async function runSplitParts'), page.indexOf('async function splitFlow'));
 assert.match(loop, /if\(!res\|\|res\.error\)\{failed=\{index:i,error:res\?\.error\|\|'no result'\};break;\}/);
 assert.ok(!/retry|again/i.test(loop.replace(/Nothing is resent automatically/, '')), 'no automatic retry in the loop');
 assert.match(loop, /Nothing is resent automatically/);
 // one approval shows the whole plan before the first part
 const flow = page.slice(page.indexOf('async function splitFlow'), page.indexOf('function renderSplitBanner'));
 assert.ok(flow.indexOf('showSplitPlan(plan,name)') < flow.indexOf('await splitChoice()') && flow.indexOf('await splitChoice()') < flow.indexOf('await runSplitParts('));
 // the failure injection of the tests is only forwarded to the worker under the test provider
 assert.match(page, /test_fail_part:params\.get\('provider'\)==='test'&&params\.get\('split_fail_part'\)/);
 // the status check runs inside the background sync chain, so a click never races it
 assert.match(page, /step\('balance',\{background:true\}\)\.then\(\(\)=>checkSplit\(\)\)\.finally/);
});

test('wiring: limits and the hint count several payments', () => {
 const page = read('../web/page.js');
 assert.match(page, /setLimit\('payment',maxPayable\(vs,relay\?\.transfer\|\|0\)\)/);
 assert.match(page, /Sent as \$\{k\} payments, each with its own fee/);
 assert.ok(read('../web/index.html').includes('id="split-confirm"'));
});
