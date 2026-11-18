# Round 102 — distinct-coordinate lazy Q22 scanner domination

The round-102 ONE deliverable is established as authored symbolic
oracle-interpreter/model mathematics: the generic lemma has the structural
DistinctReservedCoordinates side condition, Q22 distinctness is derived off
the existing Coll, and EarliestQ22ScannerDomination is a theorem. No law fact
beyond ConditionalTableLawFixed is introduced. This is not source refinement,
a campaign union, an e-cut accepted-candidate attachment, or the endpoint.
Obligation 9 as a whole remains open; obligation 4 remains DONE.

Read /Users/dominic/ZK/AGENTS.md completely, including security sections 1–8,
Round55's thirteen obligations, and the round101 lead review in
RR-LEAN-ROUND21.md (e5b106dce385b72004c528451c5f53c9d04d46af).
Initial git fetch/merge exited 0, fast-forwarding e5b106dce385 to
origin/future-version ea45d03886420d8a3b1f978ffc9ae53654633126.
Client pin remains aee17fea8c4c1a015fe04de70cef1a283be2519e.
Only new Lean/record files and the authorized Round102 master append are
changed. No Rust, emitted Lean, Aeneas/library, existing model/event, or key
is changed. No pinned emission source is used for a new refinement claim.

## Exact statements and scope

RR-LEAN-ROUND102-STATEMENTS.md contains all six complete line-numbered source
files, including every binder, definition, helper and proof. It is the full
statement inventory; the table below identifies the claims. All theorems are
in AspisRR.Round102. File names below are under lean/refine/.

| Theorem and file:line | Establishes; complete hypothesis inventory by group |
|---|---|
| presample_cell, AspisRR102ReservedSampling.lean:19 | For arbitrary Program p and complete-view rational score, a fresh cell can be sampled before p without changing its lazyMean. Generic DecidableEq I, finite nonempty A, t i = none. No protocol/law premise. |
| mean_fin_succ, same:61 | Product mean decomposition of a Fin(n+1) vector into head and tail. Generic finite nonempty A; no Prop premise. |
| presample_distinct, same:74 | Every score of arbitrary p equals the product mean of that same continuation under install address values t. Generic finite nonempty A and DecidableEq I; injective address and every reserved address initially absent. Injectivity is the authorized mathematical structural condition. |
| install_at, same:98 | Installation stores values b at address b. Generic carrier requirements; injective address. This is a table identity. |
| install_outside, same:128 | Installation preserves a cell outside the family. Generic carriers; every address b differs from i. |
| lazyMean_bound, same:140 | A bound on every supported completed-oracle evaluation bounds the actual memoized mean. Generic carriers; the stated pointwise test bound, not a probabilistic law. Used internally with deterministic linkage. |
| eval_entry, same:161 | Every logged answer equals H at its logged input. Generic carriers; actual entry membership. |
| lazyMean_eval_congr, same:172 | Equal tests on every supported completed-oracle evaluation have equal lazy means. Generic carriers; pointwise equality of the two tests. |
| lazy_sampling_domination, same:203 | Mass of ScannerEvent address P under ANY adaptive p is at most the uniform Fin8-vector mass of P. Generic carriers, DistinctReservedCoordinates address, and all addresses absent in t. ScannerEvent explicitly requires the vector's received answers in the actual log and P on that vector; no answer-independence premise. |
| domination_from_linkage, same:228 | The corresponding subevent bound from a deterministic linkage to each pre-sampled vector. Same structural/freshness hypotheses as preceding row, plus the displayed pointwise linkage for the generic event. This is NOT taken as a protocol premise: cached_background_domination proves that linkage from received chain rows and preserved background entries. |
| prefill_law, AspisRR102BackgroundSampling.lean:23 | Integrating the finite background prefill preserves every test of the original continuation view. Generic carriers only. Prefill log is analysis-only, not substituted for the experiment log. |
| prefill_agrees, same:41 | Every prefill output-table entry agrees with the original completed oracle. Generic carriers; an entry being present is the classified branch. |
| prefill_present, same:60 | Every input in the prefill list is stored with its actual received value. Generic carriers and list membership. |
| prefill_outside, same:81 | Outside-list cells are unchanged. Generic carriers and nonmembership. |
| prefill_extension, same:91 | Prefill retains each original cached value. Generic carriers and the original cache hit. |
| squeeze_eq_iff, AspisRR102Q22Distinct.lean:18 | Fixed.challengeInput s = Fixed.challengeInput t iff s = t. No Prop premise. |
| chain_states_distinct, same:35 | The eight chain states are pairwise distinct off the existing Coll. Hypotheses: log consistency with H; existing total-first-read Q budget; no existing Coll; a Round84 framed absorb whose kind differs from advance; actual absorb and seven advance read receipts. These describe the actual linked/logged branch. Equal answers at distinct inputs invoke AllAddressCollisionTrace.outputs_injective; equal advance inputs descend to the preceding states. At zero, Round84.frames_separate forces the collision alternative. No distinctness or oracle-law premise. |
| q22_distinct_off_Coll, same:63 | Derives Round101.DistinctReservedCoordinates for the eight Q22 squeeze inputs from exactly the preceding row's hypotheses. This output discharges the generic structural condition. |
| EarliestQ22ScannerDomination, AspisRR102ScannerDomination.lean:181 | For arbitrary continuation p, lazyMean of ChainScannerEvent is bounded by independent Fin8-vector mass of P. Parameters: iv,Q,x, fixed framed absorb, fixed prefix/table, arbitrary p and fixed P. Prop hypotheses ONLY: Round84.Frame x kind absorb; kind differs from advance AND squeeze; prior log entries are stored in the initial table. The first is the named source-width grammar branch; both inequalities are absorb/advance/squeeze separation branches; the cache relation is the reachable strict-prefix invariant. No distinctness, independence, domination, owner, acceptance, or law hypothesis. |
| scanOut_first, AspisRR102Q22Kernel.lean:26 | Actual bounded scanOut's result coordinate equals scanOnly; advanced states affect only the returned final state. Hypothesis n <= xs.length. Duplicate handling, early stop and exhaustion are retained. |
| vector_chainE, same:58 | Independent vector mean equals chainE for tests of the block list. No Prop premise. |
| rawScanner_indicator, same:76 | Successful RawScannerInside indicator equals the existing containsOnly test of scanOnly. No Prop premise. Failure has zero mass. |
| rawScanner_kernel, same:84 | Independent scanner containment mass <= C(|M|,22)/C(262144,22), for arbitrary M. No Prop premise or cardinality restriction. Uses the existing QuerySource.successful_subset_le through chainE_scanOut. |
| earliestQ22_coverage, same:103 | Instantiates EarliestQ22ScannerDomination with the actual bounded Q22 scanner predicate and its kernel. Exactly the same local frame/separation/cache hypotheses as EarliestQ22ScannerDomination; arbitrary M. |
| conditionalTable_earliestQ22, AspisRR102JointScannerLaw.lean:17 | The same binomial bound for the weighted complete JointCall records of S. Hypotheses: existing ConditionalTableLawFixed S n code; existing ChronologicalProviderFixed n c code; reachable-history cache relation; the same framed absorb/separation branches. The law's positive n supplies normalization. No extra probability law, coordinate distinctness premise or contract. Full statement retains private run, every tape value, rejected work and complete call log. |

Private helpers' complete statements are also present in the source inventory;
the public final theorems' axioms audits cover their dependency closures.

## The event and why the law argument is valid

The unchanged prefix log is prepended to the actual continuation log.
ChainScannerEvent (ScannerDomination:21) is an existential received chain
receipt (absorb answer, seven linked advances, eight squeeze answers), all
squeeze addresses absent in the STRICT INITIAL table, the existing total-read
budget, absence of the EXISTING BinCombinedMerkleCollision.Coll on that full
log, and P of the received block vector. Initial freshness, linkage and no-Coll
are inside the event, not conditions dividing a mass or normalizing success.
The theorem bounds an unnormalised subevent, including arbitrary out-of-order
queries, interleavings, cache hits and aborted continuations.

The generic lemma is stronger than a law-conditional statement: it is proved
from the existing lazyMean definition for arbitrary programs on an infinite
input type. No finite byte-string universe is assumed. presample_cell inducts
on the causal continuation and commutes independent fresh reads; cached reads
retain their received value. Distinctness makes the vector installation valid.
The round101 repeated-coordinate counterexample stays unchanged and excluded
by the now-explicit structural side condition, exactly as the lead authorized.

For Q22, backgroundAddresses is the absorb input plus the finite family of
ALL advance inputs, symbolically Finset.univ over State. prefill_law integrates
this background before the original continuation, without changing any test
of that continuation. The proof never evaluates/enumerates that enormous
list. Absorb/squeeze and advance/squeeze frame separation ensure this internal
prefill leaves every squeeze table cell unchanged. Conditional on these
analysis-only background values the chain states are fixed; a surviving event
itself implies their distinctness, using the descent proof. Installation of
the squeeze vector preserves all cached entries and therefore all background
values. Actual log consistency fixes every received squeeze answer to its
installed coordinate. An impossible branch contributes zero. Integrating the
background gives the stated domination without adding a protocol premise.

conditionalTable_earliestQ22 then rewrites through ConditionalTableLawFixed,
uses the provider's actual log equality, applies the interpreter theorem to
EVERY tape, and integrates the tape. Thus the requested law boundary is
explicitly checked. No additional law fact was needed or assumed.

The deterministic chain/freshness receipt still has to be attached to every
accepted reused candidate at its selected earliest cut, with its completed
owner and selected inventory. This run does not prove that attachment,
inject chains into paid indices, transport the Round98 Available' inclusion
to e, or take a campaign union. The theorem does not assume any of those
missing conclusions. It does not claim RR_honest, source conformance or a
release security bound.

## Validation actually run versus reused

RR-LEAN-ROUND102-RECEIPTS.json contains all 24 attempts, including failures,
with exact target, command, source revision/hash, full LEAN_PATH, exit, wall,
peak RSS, swaps, cgroup limits/admission/memory events and raw axioms output.
RR-LEAN-ROUND102-COLLECT.py collects evidence only. It verifies the final
hash against each exact exit-0 source and rejects any final sorryAx output.
There are 25 distinct public theorem audits (26 prints: supported
extensionality is printed twice). All use only propext, Classical.choice,
Quot.sound; squeeze_eq_iff uses only propext, Quot.sound. No emission external
or additional axiom appears in a successful final audit.

| Final W/receipts/ | Source revision | Exit | Wall seconds | Peak RSS KiB | Swaps |
|---|---|---:|---:|---:|---:|
| rr-r102-reserved-10 | d6a3909e177 | 0 | 2.36 | 4448516 | 0 |
| rr-r102-distinct-4 | c683abdc53f | 0 | 2.20 | 4436784 | 0 |
| rr-r102-background-1 | a907e87075d | 0 | 2.28 | 4439324 | 0 |
| rr-r102-scanner-4 | 00a0a30a043 | 0 | 2.39 | 4445076 | 0 |
| rr-r102-kernel-3 | 5a8fa19cb10 | 0 | 2.28 | 4440196 | 0 |
| rr-r102-joint-2 | d6a3909e177 | 0 | 2.12 | 4431448 | 0 |

Earlier failures were elaboration/rewrite/namespace issues; distinct-1 was
launched before its import object existed and failed immediately (0.08s),
not a successful proof check. The generic final proof was checked before
successful dependent/bridge checks. No failed output is accepted evidence.
No memory kill, raised heartbeat/recursion limit, or increased memory cap.

Every compile launch checked HOLD and used FV_CAP_G=8 fv_slot.sh in its own
scope, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0, one lane scope at a
time. Wrapper admission and reservations are retained. Each lean invocation
uses -j1 -M7000 -DElab.async=false. Source revisions were committed first;
files were transferred to .new and renamed into the lane src directory.
Existing lane X20 overlay and rebuild roots were reused by reference, never
copied; no retired objs path. Base X20 path SHA256 remains
f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2.
The final generic object was extended with supported-test extensionality and
its audit; unchanged dependents were not redundantly replayed. Only six new
modules were compiled. No package-wide/manifest, Aeneas, Rust, SBF, runtime,
source-emission or unchanged regression suite was run. Tiny indicator
arithmetic is symbolic; no concrete chain or large field/oracle enumeration.

Landing hygiene is recorded separately in RR-LEAN-ROUND102-LANDING.json.
It does not prove the missing accepted-candidate/campaign attachments.
Out of scope: obligations 10–13, joins (2)/(3), the endpoint, Rust conformance.
Next deliverable: earliest-cut paid/owner/inventory attachment on the same
accepted candidate, then the campaign union and epsilonCoverage attachment.
Status: target not yet established.
