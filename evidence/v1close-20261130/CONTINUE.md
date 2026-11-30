Resume on codex/pv-audit-20261130 in this worktree; only writer. Read
V1CLOSE-RESULT.md and LEDGER.tsv FIRST, then sprint-common and current notes.
notes/ms-LEAD-NOTES.md was read; baseline_public belongs to this lane.

Round 4 ends for context length, not a blocker or lead-ruling request.
154/300 actual Lean invocations. Next unused label j156. j058 was preflight-only
and is not charged. All 75 CURRENT authored Lean hashes match successful
receipts; do not repeat those compiles. Final Lean source revision and audit:
7288bec045d636c0685112b3c2a7dcd753a4ed05, V1Round4Axioms, j155 exit 0.
The report/ledger commit follows that source commit. No build is pending.

FIRST UNFINISHED STEP: finish the entering-call visible reader-law proof.
Read V1SumcheckConsistency, V1HonestPrefixFreshness, V1MaterialRecovery and
V1ClearTerminal. The consistent passing sumcheck is now proved. Compose it
with the installed prefix, then extend through circles/openings and derive
visible coverage. Do not redo any prefix/helper/arithmetic/salt core.

Completed round-four pieces:
- entered_material: actual consistent Hash, accepted prelude, successful
  semantic prefix, same recovered prefixMaterial4 on code3 AND code4, helper
  success. Uses source guard, entry and HelperReachable; installed helper
  reachability already discharges the last.
- installed_arithmetic_coverage: all .arithmetic i for i<30, regardless of
  whether the final extraMask guard passes. ClearBoundaries is discharged
  from original witness facts. installed_clear_terminal discharges the
  terminal equality from the same clear/degree/node facts.
- entered_prelude_publication_coverage: precommit 0, sourceBinding i<2 and
  BOTH salt blocks i<2*2^18. No extra coverage/sampler premise.
- guard_pass_or_refuses and the three decoder bridges: branch on a passing
  length-ten alpha OR refusal on every such list. The latter now discharges
  the stronger decoder-level premise of expect_attemptLaw_declines. NEVER
  assume Payment.earlyGuard is constant; it includes emitted guards.
- honest_prefix_before_arithmetic: BeforeSemanticRow 15 for ANY honestCode3
  execution, under source guard and C2 encoding width 128. Its accepted C1
  width is derived from accepted_width35. It includes prelude, both trees,
  all 15 semantic rows and stopped branches.
- extend_row_preserving, contained_eval_preserved, consistent_challenge_rows:
  actual consistent Hash extensions preserving earlier eval, for adaptive
  protocol-shaped payloads and a trace-size bound.
- consistent_passing_sumcheck: ANY length-ten alpha passing fixed extraMaskOk
  can be realized by one Hash preserving an earlier program. Returns an
  actual SumPath4, cut=none and cursor.alpha=alpha. Intermediate obligations
  are boundary/terminal equalities, BeforeSemanticRow 15, and
  2*(earlier trace length+30)<2^128. The first two installed clear lemmas and
  complete-prefix freshness are now available. Compose them; discharge room
  from existing pinned trace bounds. No new premise belongs in a headline.
- callExpectation_map_bounded: per-attempt law equality only for k<limit;
  k+n≤limit. Use limit=8 with environment_public. This fixes the old all-Nat
  mismatch without adding an unused-attempt hypothesis.

Exact next proof route:
1. Instantiate p=honestCode3 in consistent_passing_sumcheck using the material
   from entered_material. Preserve the entire prefix eval so prefixMaterial4
   continues to identify the SAME semantic/material data. Fixed padding was
   selected before extension: accepted_padding plus preserved prefix is needed
   to identify the source-selected padding under the new oracle.
   Bound p's trace via prelude bound + prefix_len_le40/semantic_len_le40,
   A40_eq/B40_eq and height18_count36s. These constants are small symbolic
   counts, not concrete trees. Do not normalize tree/stream/salt executions.
   The installed encodeC2 has the fixed width required by freshness.
2. Extend rows 25/26 while preserving prefix AND actual successful sumcheck.
   BeforeSemanticRow advances through rows using row_reads_before_next;
   row lengths are 3. Program circle samples to the existing distinct fallback
   outputs (circle_sample_low68/fallback_circles_distinct68). Reuse those
   symbolic circle theorems; do not evaluate circleMap4 exponentiation.
   The generic row extension gives challenge q; circleSample4 depends only on
   Semantic.sample of the squeezed answer, so connect that explicitly.
3. Recover material/stage on the whole consistent trace, then reach the
   opening scanner/folded tree. Existing reads40_cover requires a reached
   Stage27 and Glob38; it is not a reachability theorem. Derive the necessary
   TC and TR coordinates, including scanner/circle/opening and replay parents.
   Public guards can refuse: split at the exact visibility point, don't demand
   unconditional successful coverage in an unobservable branch.
4. Compose the existing public reader laws with attempt expectation, decode
   finitePublishX on its actual image, then bounded retry transport. Baseline
   normalization from raw data/allocation model and common observation-support
   encoding still need explicit equalities. A zero-witness valid call cannot
   substitute for universal reader-law invariance.

Round-two law/footprint pieces to reuse:
- V1Simulator.simLaw and simLawOnPublicOracle are compiled PUBLIC-ONLY candidate
  definitions: PublicView, fixed protocol, fresh PC50, public anchor, publish0,
  raw observation event. No pre/call/source cover. Oracle uses InstalledAddress
  / publicAddressUnion over all finite column arrays; zero columns only witness
  anchor membership, with publicAnchor_value proving its public bytes.
- V1FieldKernel.field_expect_delta, V1AttemptExpectation.expect_attemptLaw:
  exact rational expectations, issued public record + failure + environment +
  gates + field publisher. V1FieldNormalization.publicFieldExpect_const gives
  normalization from the existing nonempty support construction.
- V1ReplayTC/V1PublicTC: ONE joint distribution for control, complete scanner
  list and all 115 transcript answers, conditional on CoversReplayTC.
- V1PublicationFootprint/V1ReplayFootprint: entire publication and replay factor
  through fullPublicationSlots qs, including roots, salts, leaves/siblings,
  parent replay and source heads. Coordinates depend on query positions only.
- V1TRCoordinates/V1PublicPublicationLaw: finite tape restriction preserving
  repeated-coordinate correlations. CoversTR includes coverage and non-TC/J
  partition. Do not add either cover predicate to PublicView or the headline.
- publicI52_canonical_total and canonicalCall_native normalize the raw model
  using the original totality premises; whole baseline transport still open.
- expect_callLaw and callExpectation_map_bounded transport raw full Publication
  without requiring a Fintype on that raw type. Publish0 can be identity.

Common observer/carrier transport remains. ms-carriers branch was read only;
AdaptiveAspisPublicProof STILL assumes BaselinePublic. Its source 3727b02ba11
and prior 42/42 replay do not prove this lane's obligation. No new ms-carriers
objects imported. Copy sources with pinned provenance before importing objects,
or mirror pure carrier constructions. Preserve out-of-local-carrier observer
queries and their answers; don't drop them.

C still needs the unchanged-bound privacy_one_spend_simulated, twice-bound
privacy_one_spend_two_witness, and its 100-bit corollary, each with both original
premise lists where applicable. A SHARED wallet law and fixed protocol functions
are required. Independent entropy/product bounds do not equate wallet laws.
V1TwoWitnessCore is only the numerical triangle, not the requested theorem.
D's full-publication fixed-payment theorems and 2 exact leak controls remain
compiled; integrate them with eventual B/C. C1/runtime refinement stays open.

E: selected source closure 4503, missing 0, selected ambiguity/stale hashes 0.
Root V1Round4Axioms. Official checker retains four known archival collisions;
compiler uses the published SELECTION.tsv binding, LEAD TO CONFIRM. See report.
Clean replay UNRUN pending B/C. tools/clean_replay.py is prepared, runtime
untested. Archive all manifest sources, then ONE empty-project-object replay
when semantic and focused targets are green. Do not substitute cached compiles.

Host lane project-offloads/codex-pv-v1close/, at most TWO scopes. Focused jobs
MemoryHigh=5G/MemoryMax=6G/MemorySwapMax=0, turn.sh admission, disk floor64GiB,
-j1 -M5000 -DElab.async=false, 120-second timeout. No local Lean. Helpers:
submit_focused.py(label,module) archives COMMITTED lane sources with live
BUILD_SSH; focused_status.py is read-only and creates no scope;
collect_receipts.py uses a 2G scope, so run only after build scopes end.
No unchanged full regression or successful target rerun. Round-four concrete
material proof exhausted memory repeatedly; all counts were abstracted BEFORE
proof checking, then specialized by a named equality. j140/j141/j148 resolve
that goal at the same cap. ATTEMPTS.md records every failed form and replacement.
No selected source, emission, program, wallet/key changed. No push.
