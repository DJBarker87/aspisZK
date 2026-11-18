# RR-LEAN Round 134 record

**Requested deliverable NOT completed.** The actual two-run stopped-history
certificate, the real-game bound
`Pr[HiddenLabelQuery] <= 64*(C_H+k*2276439)*B/2^256`, and epsilon12 remain OPEN.
No false-obligation STOP or complete-game counterexample is claimed.
This round supplies an online stopped interpreter and its exact execution law,
a component of the requested certificate, not a replacement for it.

Initial fetch/merge exit0: fast-forward 5e6be4958b6 to
ab5fdfbd336ce7cd079081056ac4782e41f94c96 (origin/future-version).
Read all /Users/dominic/ZK/AGENTS.md, including security1–8, the Round133
lead review, and the entire thirteen-item list at the end of Round55.
Client pin checked as a commit object:
aee17fea8c4c1a015fe04de70cef1a283be2519e, unchanged.
Read ASPIS-PIN-RECORD.md; no newer Pool/X21 or emission-refinement credit.
No Rust, emission, existing event, old proof, or model definition edited.
All additions are new files except the explicitly authorized master append.

## Statements, scope, and limits

All results are MODEL interpreter theorems in
`lean/refine/AspisRR134StoppedExecution.lean`.
RR-LEAN-ROUND134-STATEMENTS.md contains the complete line-numbered source,
including all definitions, full statements, proofs, and source hash.
They are not emitted-source helper theorems, source-to-model refinements,
client conformance, or a composed security theorem.

- `map_law` (line40), `eval_map` (line53): changing only a program's output
  changes its evaluated/lazy output by exactly that function, retaining its
  ordinary read log. No execution/security premise.
- `collect_run` (line70): for EVERY actual VisitTrace tree and oracle, collect
  returns EXACTLY the existing run's ordinary log, origin-tagged query answers,
  and final outcome. No accepted-run restriction, call-count, freshness, or
  source-shape premise. Visits issue no query; their source continuations are
  retained. In particular P can be the existing VisitTrace.experiment applied
  to VisitTrace.game, without changing either definition.
- `stopping_law` (line112): equality under EVERY rational test of the retained
  tagged prefix and exit reason, between online stopped execution and cutting
  the full collected execution. This is an actual lazyMean equality, not a
  deterministic trace truncation asserted to preserve a distribution.
  The source tree's continuations consume the actual answers. All query
  origins update the full memo table; no baseline entry is repaired or
  resampled. A cache hit leaves that table unchanged extensionally. The
  triggering query is issued and retained, with its actual answer, before
  exit. No later query executes. Hidden takes priority if both tests hold.
- `constant_law` (line103): a constant lazyMean test remains constant; used
  to remove the unobserved suffix in the exact stopping law.
- `hiddenEver_iff` (line162): recursive chronological hidden-input detection
  equals EXACTLY Round133.HiddenLabelQuery on the origin/input projection,
  with inventory index n+i. No change of origin set, labels, visibility, or
  literal 32-byte window predicate. n=0 recovers the original indices.
- `cut_cover` (line194): a full-run hidden hit implies stopped exit hidden
  OR stopped exit cached. The second disjunct is explicit, not discarded.
- `cut_hidden_sound` (line211): a stopped hidden marker implies a full-run
  hidden hit. No precondition.
- `first_hit_unless_cached` (line228): the reverse event implication holds
  when the stopped result is not cached. This is a CONDITIONAL logical helper,
  not proof that actual histories avoid cache stops.
- `output_mono` (line235): generic monotonicity of output tests.
- `stopped_event_cover` (line249): the actual full collected-run hidden-hit
  mass is at most the online stopped hidden-OR-cached marker mass. This has
  NO coverage, freshness, entropy or assumed mass premise. It does NOT bound
  the latter mass by the requested coefficient.

`cachedParent` tests exactly simulator origin, a literal Fixed.nodeAddress
shape, and presence in the FULL current table. It includes repeats of the
same build coordinate. It is not an assertion that every cached parent is a
cross-instance duplicate, and does not equate the cache marker with existing
Coll or DuplicateHonestLeaf.

## Every hypothesis / parameter

All type parameters, programs, oracles, tables, functions, indices, lists and
scores displayed above are data. Fintype/Nonempty/DecidableEq instances are
ordinary mathematical interpreter requirements; they carry no requested fact.

The only extra logical premises in this module are:

1. `output_mono.bound`: pointwise f<=g, the generic order-theory premise;
   discharged explicitly by cut_cover in stopped_event_cover.
2. `first_hit_unless_cached.survives`: the exact stopped result is not cached.
   This is the named cached-parent exclusion in the user's stopping brief,
   exposed only to identify the limit of event preservation. It is NOT added
   to a game-bound theorem and is NOT claimed proved for the actual game.

`honest shown : Nat -> List State` are the exact supplied cut-indexed inventory
data used by Round133.HiddenLabelQuery. This round DOES NOT derive them from
completed visits or a B-slot product-uniform sample. The theorem quantifies
over them, rather than placing their desired laws inside a structure.

No new coverage hypothesis is introduced. No new axiom, contract, structure
carrying a security conclusion, platform assumption, or entropy assertion.
The successful final source has eleven #print axioms results: eval_map uses
[propext]; the other ten use [propext, Classical.choice, Quot.sound]. No
external/emitted axiom occurs. Failed elaborations are preserved in receipts
and are not counted as proofs.

## Why the ONE requested certificate is still missing

Before this round: Round133.stopAtFirst was an offline list transformer;
Round133.stopped_compression_kernel required an uninstantiated
Round132.StoppedCoverage and label-blind reference program.
After this round: online stopping has an exact execution law on the unchanged
operational tree, and the cache-stop mass is exposed explicitly. The same
uninstantiated certificate is NOT discharged.

Specifically not proved:

1. For the ACTUAL source-shaped game, construct the two full-cache runs and
   the label-blind reference continuation, retaining every baseline answer and
   controlling counterfactual cached parents as well as actual cached parents.
2. Associate arbitrary cached reads with actual honest subbuilds, including
   repeated coordinates; route the cache stop without losing an uncharged
   branch. Round132's distinct-coordinate descent is insufficient to identify
   ALL exits of this stopper with DuplicateHonestLeaf or existing Coll.
3. Attach the chronological actual unseen inventories to uniform B slots and
   attach the reference campaign compression budget. No law follows merely
   from collect_run or stopping_law.

Thus first_hit_unless_cached cannot be used to claim unconditional real-game
HiddenLabelQuery mass preservation. The honest/cache event interaction has
not been solved by adding an unproved survives premise. No numerical mass
bound or epsilon12 composition is claimed. No counterexample to the full
requested bound is asserted.

## Validation

RR-LEAN-ROUND134-RECEIPTS.json preserves ALL FIVE attempts, exact commands,
source revisions and hashes, full LEAN_PATH, exit statuses, wall times,
peak RSS, swap, scope limits/admission, compiler output and axiom audits.
RR-LEAN-ROUND134-COLLECT.py only reads receipts and source statements.

Final exact target: AspisRR134StoppedExecution.lean.
Source SHA256: 92e2157bee03fe74697c247ae02a0278a3a856469c3bb7cdcaf647c5afa0aa7b.
Source revision: ef3be6dd8cffeb3cc0fcb741eaccf9c025ed27e6.
Attempt rr-r134-stop-5: exit0; wall3.55s; peak RSS4463564KiB; swaps0.
Cgroup memory.peak376242176 bytes; MemoryHigh6442450944,
MemoryMax8589934592, MemorySwapMax0. Admission: two other scopes,
aggregate MemoryMax6442450944 bytes, MemAvailable57876316160, load2.

Command: FV_CAP_G=8 bash W/fv_slot.sh rr-r134-stop-5 120 bash
W/p0/rr/rr50-compile.sh AspisRR134StoppedExecution ef3be6dd8cf.
Compiler: lean -j1 -M7000 -DElab.async=false, pinned4.36.0-rc2.
Every launch checked W/p0/HOLD immediately before the capped wrapper;
rr50-compile.sh also checked it. No HOLD encountered. One scope at a time.
Fresh objs-x20 overlay first, followed by EXACT contents of X20's final
lean_path_verifier_bind.txt, recorded in each receipt. No retired objects,
object-tree copy, dependency rebuild, resource failure or cap increase.
Host lane footprint100MiB. No emission source used; its historical hashes
are not asserted rechecked. Dependencies reused by reference in X20.

Attempts1,3,4 failed elaboration (not resources); attempt2 passed before
additional source changes. Attempt5 is the final exact-source evidence.
No unchanged successful regression or full manifest replay. No runtime,
Aeneas, Rust/SBF or unrelated gate rerun. Landing review recorded separately.

Obligation4 remains DONE in its accepted Round90 conditional-model scope.
Obligation12 remains OPEN; optional epsilon12 NOT attempted past missing
certificate. Out of scope: obligations11–13 beyond the expressly requested
obligation12 work; joins; the endpoint; Rust/client conformance.
Next deliverable remains the actual two-run/cache-routing/B-slot inventory
certificate and requested real-game coefficient, then epsilon12.
Status: target not yet established.


Round134 landing review: review_landing.py HEAD origin/future-version exit0,
wall0.564s; reviewed27623657136 against69b32ebce74.
Receipt: RR-LEAN-ROUND134-LANDING.json. Reports1/1 final exact-source clean
X20 compile, no forbidden constructs, raised limits, missing source hashes,
successful-source sorryAx, co-author lines or out-of-lane paths. The only
non-additive path is the authorized master append. Final fetch/merge exit0;
merged StateRaw round12 files only, no Round134 source/dependency change.
No unchanged proof replay. No X21/Pool credit. Changes after review are records
only. Actual two-run certificate, real-game numerical bound and epsilon12
remain OPEN. Status: target not yet established.
