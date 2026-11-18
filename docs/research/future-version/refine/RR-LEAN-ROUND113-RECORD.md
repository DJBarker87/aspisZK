# Round 113 — chronological E'_j and accepted-event inclusion

The ONE deliverable is established at conditional authored operational-model
scope: `AspisRR.Round113.accepted_E_prime_inclusion` proves that the same
accepted reused event off the five charged events belongs to `∃ j, E'_j`.
This is campaign step 1 of 3. No probability inequality, epsilonCoverage
attachment, source refinement or endpoint is claimed.

Initial HEAD 3b0265497a95c0a532af7d45fc9271c72819028a. Fetched origin and
merged origin/future-version FIRST, exit0, already up to date at
7bc5baccfd60c8b310558d2b952a251f278c83ce. Read the complete root AGENTS.md
(including security sections 1–8), worktree AGENTS.md, Round55's thirteen-item
obligation list and the Round112 lead review at RR-LEAN-ROUND21.md:7602.
Client pin aee17fea8c4c1a015fe04de70cef1a283be2519e; X20 as requested.
These are authored-model results with no Pool-dependent credit or emission
imports added. No Rust, emitted Lean, library, existing proof or model changed.
Three new Lean files and new records; the authorized Round113 master append
is the sole existing-file modification. No wallets or keys were used.

## Exact event and claim

Full line-numbered definitions, statements AND proofs of every new theorem
are in RR-LEAN-ROUND113-STATEMENTS.md (generated from the committed sources).
All statements below are in namespace AspisRR.Round113.

- AspisRR113ChronologicalEvent.lean:16 `AbsorbAt` certifies only strict-prefix
  chain producers, their frame, and the current address at the selected block.
  `selectedAbsorb` (:22) chooses solely from this prefix certificate, without
  the current answer, scanner output, candidate proof or final observation.
- `prefixTable` (:33) folds chronological `put` updates from emptyTable over
  the strict prefix, including repeated queries. `PaidOrFinal` (:55) is paid
  origin (adversary or sampler), OR `j = Round111.finalIndex D (run H T)`
  with verifier origin and final completed-call inventory. Thus the final
  branch names ONE chronological index, not every verifier cut.
- `E'_j` (:63) existentially exposes the actual cut f at CHRONOLOGICAL j,
  `f.beforeLog.length = j`, the unchanged Round110 prefix selector's s,
  Eligible'(prefixOfCut f) s, PaidOrFinal, and Round102.ChainScannerEvent.
  The latter uses selectedAbsorb, the strict-prefix cache, the ACTUAL suffix
  `(run H T).1.drop j`, and RawScannerInside of
  `Round73.opened f (s.owner.2.1,s.kind.val)`. Its full concatenated log
  contains ChainReceipt (absorb, all seven advances, ALL EIGHT squeeze
  answers), all-eight initial squeeze absence, total first-read budget Q,
  no BinCombinedMerkleCollision.Coll, and successful scanner containment.
  None of these four clean-event conditions is discarded or moved to a new
  game premise. The event has no accepted-candidate input.
- AspisRR113Inclusion.lean:80 `accepted_E_prime_inclusion` has the SAME game,
  experiment, quantifiers and operational premises as Round111, and concludes
  `∃ j, E'_j D iv Q H T j`. It derives a candidate with
  Round56.accepted_candidate; it does not assume one. It calls
  Round111.earliest_E_i_inclusion, retaining its chronological j, all-eight
  freshness witness and paid-or-final witness. All-eight cache absence is
  derived from that freshness and the actual cut prefix. The full chain is
  derived from actual row-31 logged reads; selected-chain agreement is
  proved off the existing Collision event. Raw containment is transported
  symbolically from Round111's selected scanner. Prefix plus actual suffix
  is proved equal to the same completed log before applying budget/no-Coll.

The union claim is represented by existential membership, not by an
independent law assumption. `PaidOrFinal` retains the existing run-dependent
finalIndex: no stopping-time, prefix measurability or conditional-law claim
for it is made. Establishing the per-index bound remains round114 work;
round115 must count paid/final indices and compose the uniform historical-k
envelope. This record does not infer either result from deterministic
selection or final-slot agreement.

## Hypotheses and statement audit

Main theorem, AspisRR113Inclusion.lean:80–99, full statement in STATEMENTS:

1. `provider : ChronologicalProviderFixed n c code`: retained Round111
   operational provider premise, named by the brief's unchanged-premise scope.
2. `law : ConditionalTableLawFixed (Round47.simulator runs) n code`: same
   retained joint/table-law premise; not an added independent scanner law.
3. `sourceBudget : Round71.SourceOpeningBudget code`: same retained per-call
   source opening budget. No uniform-k premise is introduced this round.
4. `Round95.HonestRunsClassified code z.2.2.2`: same classified honest runs.
5. `∀ K, firstReads emptyTable (eval K (erase T)).1 ≤ Q`: same universal
   TOTAL-read budget; instantiated at H for the SAME observed log.
6. `RootSplit.ReusedAccept (Round47.own T) (eval H (erase T)) coins`: the
   accepted reused event being included, same observation and candidate.
7. Exclusions `¬ MissingLabelSHA2 D z`, `¬ Collision iv Q z`,
   `¬ DuplicateHonestLeaf z`, `¬ Outside2 D z`, `¬ Reuse D z`: the unchanged
   five charged events, all retained exactly, not replaced by alternate arms.
8. `(eval H (erase T)).2.1.hashCalls ≤ Q_H` and
   `Round75.samplerReads H T = Q_S`: the unchanged paid query accounting;
   Q_S remains explicit. No new counting or per-index mass estimate is assumed.

Other arguments H,x0,iv,n,c,Q,Q_H,Q_S,sample,runs,code,nc,pc,adv,D,coins
are the same experiment data as Round111. No precondition was strengthened,
no event weakened and no assumption was hidden in a new structure/class.
The fixed-candidate universal tail of Round111 is consumed with a candidate
PROVED from acceptance; it is absent from the exported theorem's premises.

Auxiliary theorem hypotheses (full statements and proofs in STATEMENTS):

| Theorem / source line | Exact role and hypotheses |
| --- | --- |
| scanner_raw / ChainReceipt:15 | H,a,S and ScannerInside H (H a) S; deterministic representation transport to RawScannerInside, not a law. The inside witness is derived from Round111 in the bridge. |
| accepted_logged_chain / ChainReceipt:40 | D,P,H and actual run40 acceptance; derives frame, full logged receipt and all-eight actual address equations. No logged-chain premise. Model theorem, not Rust refinement. |
| selectedAbsorb_spec / ChronologicalEvent:25 | f,s and Eligible' f s; extracts the prefix's absorb witness. |
| prefixTable_absent / ChronologicalEvent:36 | log,a and absence of every (a,value) pair; proves cache absence by symbolic list induction. The main theorem derives this absence. |
| selectedAbsorb_eq / ChronologicalEvent:76 | H,iv,Q,log,f,s; prefix inclusion, oracle consistency, total budget, no-Coll, Eligible', a framed opening chain's full receipt, and same coordinate address. Pure receipt agreement; all premises derived in the main proof from the actual accepted observation and Round111. No new exported game premise. |
| observed_logged_chain / Inclusion:18 | H,G,D and acceptance of the actual experiment; replays the SAME recorded oracle and applies accepted_logged_chain. No receipt or freshness premise. |
| earliest_finalIndex / Inclusion:53 | D,H,T,j,f, actual atCut, d, address equality, and all-eight earliest occurrence witness; derives deterministic finalIndex=j. All supplied by Round111, no probabilistic claim. |
| accepted_E_prime_inclusion / Inclusion:80 | The unchanged premises listed above; accepted-event inclusion into the chronological union. |

Every theorem is model mathematics. None is an emitted source-helper
refinement, complete source-to-model refinement, composed security theorem,
or frozen artifact release claim. Obligation4 remains DONE at the Round90
lead-accepted conditional authored operational-model scope; this round neither
weakens nor re-proves its statement. Obligation9 remains OPEN overall.

## Validation and exact receipts

RR-LEAN-ROUND113-RECEIPTS.json contains every raw receipt, exact source
revision/hash, full X20 LEAN_PATH, command, exit, wall time, peak RSS, swaps,
8 GiB cgroup limits, zero-swap limit, admission reservation and axioms output.
RR-LEAN-ROUND113-COLLECT.py only collects evidence and full source statements;
it never launches compilation. Each compile used a new attempt name and
`FV_CAP_G=8 bash W/fv_slot.sh ATTEMPT 180 bash W/p0/rr/rr50-compile.sh TARGET REV`,
whose recorded Lean invocation is `lean -j1 -M7000 -DElab.async=false -o ...`.
W=/home/dombarker/project-offloads/future-version-20261111.

| Attempt | Target | Source revision | Exit | Wall | Peak RSS KiB | Swap |
| --- | --- | --- | --- | --- | --- | --- |
| rr-r113-receipt-1 | AspisRR113ChainReceipt | 744b709eb4a | 1 | 2.18s | 4429000 | 0 |
| rr-r113-receipt-2 | AspisRR113ChainReceipt | 083871599bb | 0 | 2.35s | 4438928 | 0 |
| rr-r113-event-1 | AspisRR113ChronologicalEvent | 0bf7b6025af | 0 | 2.27s | 4438852 | 0 |
| rr-r113-inclusion-1 | AspisRR113Inclusion | 22c76cd9819 | 1 | 2.52s | 4434492 | 0 |
| rr-r113-inclusion-2 | AspisRR113Inclusion | 5bbb1481dea | 0 | 2.57s | 4441808 | 0 |

First failure: address notation required final definitional equality, and two
no-progress dsimp steps. Corrected before retry. Second failure: the suffix
recombination rewrite needed explicit definitional alignment to z. Corrected
before retry. Neither was resource pressure or a counterexample. Failed
attempts' sorryAx diagnostic output is retained as failure evidence only.

Successful #print axioms: prefixTable_absent uses [propext]; all seven other
new theorems use exactly [propext, Classical.choice, Quot.sound]. No emission
external, sorryAx, custom axiom or ofReduceBool appears in successful evidence.
Only harmless deprecation/unnecessary-simpa warnings remain.

Smallest new symbolic helper compiled first, then the event/agreement helper,
then the accepted inclusion bridge. Every launch checked HOLD immediately;
the compile wrapper checked it again. One scope at a time, MemoryHigh=6 GiB,
MemoryMax=8 GiB, MemorySwapMax=0. The existing X20-only rr/objs-x20 overlay
and recorded rebuild roots were reused by reference; no retired overlay or
copied object tree. No package, full manifest, Rust/Aeneas/SBF, concrete
scanner/numeral reduction or unrelated regression was run. Unchanged
Round111/Round102 and their dependency evidence is reused, not recompiled.
No emitted source was read or used for a new refinement claim, so no new
emission hash-check receipt is claimed. review_landing.py is recorded
separately; landing hygiene itself proves no model statement.

Out of scope: obligations10–13; joins(2)/(3); the endpoint; Rust conformance.
Next deliverable: round114 per-chronological-index conditional bound; then
round115 sum and uniform historical-k envelope. Status: target not yet established.

Round113 landing review: review_landing.py HEAD origin/future-version exit0,
wall0.360s, reviewed d6638e1383e against7bc5baccfd60, trial merged tree
d4d3a9ad652d. **3/3 exact-source clean X20 compile entries**; no successful
committed-source sorryAx, unsound constructs, raised limits, missing source
hashes, co-author lines or out-of-lane changes. Master append is the only
non-additive change. X21 informational; no Pool-dependent credit claimed.
Final fetch/merge exit0 integrated origin/future-version7bc5baccfd60 in
d6638e1383e with no source-tree change relative to its lane parent. Exact-source
compile evidence is reused; subsequent changes are records only.
Round113 ONE inclusion deliverable DONE; obligation4 DONE at its accepted
scope; obligation9 OPEN overall. Status: target not yet established.
