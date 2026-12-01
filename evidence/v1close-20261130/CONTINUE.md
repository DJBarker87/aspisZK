# Round-five handoff: start C, do not redo B

Read V1CLOSE-RESULT.md and LEDGER.tsv FIRST, then sprint-common/rules/AGENTS and
/Users/dominic/aspis-streamb-infra/notes/ms-LEAD-NOTES.md. Sole writer here. All
new/carried files remain under evidence/v1close-20261130/. No selected/emitted
source edits, no pushes, no local Lean, no keys touched.

233/300 actual Lean invocations used; NEXT LABEL j235 (j058 was preflight only).
67 compiles remain. All 114 current Lean source hashes have successful receipts.
Final source commit efe85e817cd; final audit j234 exit0, 8.84s, 4852716KiB, swap0.
63 round-five declarations audited, standard axioms only. Do not rebuild these.
No scope remains running. Report mirrors the external report byte for byte.

## What is now proved

V1BaselinePublic.baseline_public_at_anchor proves the scalar equality
baselineInput62 ... s (Hsource,pc) publish0 observe =
simLaw ... (pubView s store) pc (Hsource (anchor57 s store)) publish0 observe.
Premises: original instance binding to I52 with layout25, source public guard,
witnessValidClear_added, original allocation totality, displayed protocol
shape/family/cardinality. No coverage/guard-pass/freshness/path premise remains.
It covers initial terminal branches and all eight retries.

V1BaselineCommon.baseline_public gives the public COMMON ORACLE form:
- Source is I52 with total callbacks fixed true;
- H lives on InstalledAddress/PublicAddress(publicI52, pubView Source store),
  the union over ALL finite pre-column arrays;
- source oracle is H composed with originalAddressIn;
- RHS is simLawOnPublicOracle, with no selected pre/private data argument;
- observe takes the ENTIRE common H, so the identity does not drop queries
  outside the selected source's address carrier.
The fixed-true callback restriction is extensionally implied by the original
allocation totality premises (total_weights_fixed / total_evaluation_fixed).
V1AnchorTransport.original_anchor_public identifies the restricted anchor.

The scalar simLaw does not take append index or R0P variant. Its union-oracle
wrapper retains these as fixed public/protocol parameters. For the pinned
instance, SatCall:99 fixes 0/privateTransfer; semantic_index and the SatClose
bindings tie them to semanticPublic's transition/variant. A broader family
varying those public inputs must reindex the carrier, not treat them as secrets.

Coverage and equality chain (all compiled, do not redo):
- installed_arithmetic_success: actual consistent Hash through arithmetic;
- opening material recovered on that actual trace; syntactic PPath thereafter
  suffices for role coverage without successful Hash opening/final guard;
- installed_replayTC_coverage: all decoder reads +115 transcript coordinates;
- installed_TR_coverage: all full publication/replay reads, any Reader40;
- installed_fullPublication_law, publishX_kernel_average, visible_kernel_public:
  preserve joint correlations, complete scanner lists and all publication fields;
- expect_attemptLaw_decoded / finite_attempt_public: raw output decoding;
- covered_attempt_simulator / installed_attempt_public: exhaustive public guard
  split, no coverage or passing-alpha premise in the installed theorem;
- finite_retry_public / installed_call_public: exact complete retry transport;
- simAttemptExpect_declines/terminal and simLaw_terminal: public failure branches.

## FIRST UNFINISHED STEP: C, common TwoPhase observer distance

1. Lift the published real-call distance theorem to arbitrary TwoPhase observers
   on the public address and observation carriers. This is NOT supplied merely
   by baseline_public. Preserve source-external queries/answers, adaptive query
   budgets, retained phase-one state and phase-two observations. Treat the
   outside oracle as independent fixed context when reducing to a source oracle,
   then average over it; do not erase it or assert the observer stays inside.
2. Finish lossless common observation/full-publication encoding. Existing
   PublicObservation/publicObservationUnion and observationIn provide the union
   types and injective maps. Original source data normalization has
   canonicalCall_native / canonicalCall_source / publicI52_canonical_total.
   Check both native outputs AND modeled full publications; fixed-payment
   V1FullPublication support alone is not a public family support.
3. Substitute baseline_public (or baseline_public_at_anchor under a different
   public envelope). No new BaselinePublic hypothesis should remain.
4. State privacy_one_spend_simulated with unchanged bound, then
   privacy_one_spend_two_witness for equal PublicView and fixed protocol data,
   both original twenty-premise lists, and ONE SHARED wallet law. Independent
   entropy/product assumptions alone do not equate two nonce distributions.
   Use V1TwoWitnessCore's triangle and 100-bit arithmetic: it already gives
   twice ((Q1+Q2+1)/2^100); it is not the final theorem. #print axioms on all
   three requested final declarations.
5. Integrate D's full-publication fixed-payment instance with the new statement,
   and compile the two exact leak-control rejections against that interface.
   Existing V1FixedControls has 2/2 shared-function-binding rejections; the
   existing fixed-payment theorem still names baselineInput62. No C1 closure.
6. E: refresh source closure AFTER the final source changes, audit once, then
   ONE empty-project-object replay. Do not run the full replay before C/D pass.

## Related branch read-only reuse

Latest inspected ms-carriers source: dff381da44e41208eabe0432e2ded72d174e8add,
branch codex/pv-ms-carriers-20261130. AdaptiveAspisPublicProof still assumes
BaselinePublic, now this lane has a concrete public factorization. Look at:
CarrierTransport, CarrierProjection, CarrierIdealTransport, ObserverHitTransport,
AdaptiveNativeTransport, AdaptiveWalletTransport, AdaptiveAspisProof and
AdaptiveAspisStatement under evidence/ms-carriers-20261130/lean.
The generic observer/carrier lemmas may avoid re-proving the lift. A carrier
union over only two selected witnesses is common but not necessarily public-
view-only; preserve the public envelope requirement. No new source/object from
that branch was imported this round. Copy required source at a named commit and
record provenance BEFORE importing exact matching cached objects; never write
another worktree. Existing host_probe has no ms-carriers object root yet.

## Resource and proof lessons

Use submit_focused.py jNNN Module with live BUILD_SSH supplied externally;
archives COMMITTED lane sources. focused_status.py is read-only. Collect via
collect_receipts.py only after compile scopes end (collector uses a 2G scope).
Host lane project-offloads/codex-pv-v1close/, at most two scopes, turn.sh,
MemoryHigh5G/MemoryMax6G/Swap0, disk floor64GiB, -j1 -M5000, async off,
120s timeout. No host identities in committed/reported files. No uncapped jobs.

- Keep concrete tree/salt counts symbolic before proof checking. Generic
  record_program_path + salts_record_path + folded_tree_path replaced memory
  failures at unchanged cap. ATTEMPTS.md has exact replacements.
- Differing Fintype enumerations can print identically but fail rw/rfl.
  V1FiniteEnumeration.push_uniform_enumeration proves their equality without
  reduction. covered_attempt_simulator transports the sampler scalar with that
  lemma, then unfolds only simAttemptExpect and uses congr! for the kernel.
  Forcing high-priority Classical.decEq caused two timeout experiments; do not
  repeat that route. The installed wrapper now only supplies coverage/bindings.
- Keep callExpectation opaque when applying the bounded retry transport; direct
  reduction of the eight-level kernel exhausted heartbeats. finite_retry_public
  has the working pattern. Do not unfold the recursive law to normalize it.
- The baseline proof uses congr! after unfolding baselineInput62/dig38, retaining
  other large definitions opaque. I52 is a reducible abbrev: do not attempt to
  mark it irreducible or enable unsafe reducibility. Current proof is green.

## Manifest state

Selected closure at efe85e817cd: 4542 modules, missing0, selected ambiguity0,
stale hashes0. Root V1Round5Axioms. Official checker exit3:4514 modules, missing0,
four old archival collisions (BinMerkle32Path/BinMerkleNodeCodec/EmptyRoots/
Occupancy). Continue under published SELECTION.tsv binding, LEAD TO CONFIRM;
this is not a new blocker. Clean replay UNRUN. clean_replay.py is prepared and
Python-syntax checked, runtime untested. Exact receipts and axiom sets committed.
