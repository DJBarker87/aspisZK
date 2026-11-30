A: law reads a private field yes (secret-capturing s.arith4.extraMaskOk at the unrestricted interface); B baseline_public residual (public-only simLaw defined, full publisher law compiled under explicit coverage); C two-witness and simulator theorems residual; D full-publication fixed-payment instance restated, controls rejected 2 of 2 at shared-protocol binding (B/C integration residual); E 4455-module selected manifest, clean replay pending; compiles used 79/300; tip: HEAD for receipts/report, final Lean-source revision 4d4fe6427f297f970a23588c70cadcb6038d9a58.

V1 remains open. Round 2 defines a public-only simulator candidate and supplies the full challenge/publication/replay law components. It does not prove the equality with baselineInput62. All 40 current authored Lean files match successful source-hash receipts; no current file is left failing. The first unfinished step is visible-reader coverage/invariance for entering admissible calls, followed by baseline and observer transport. CONTINUE.md gives the exact remaining targets. This handoff is for context length, not a six-attempt blocker or a lead-ruling request.

## Round 2: exact progress

V1Simulator.simLaw is now a compiled definition. Its inputs are PublicView, fixed protocol parameters, fresh PC50, the public anchor answer, publish0 and a raw observation event. It has no selected pre columns, call record, source cover, or witness-capturing data argument. simLawOnPublicOracle uses the publicAddressUnion/InstalledAddress family built in round 1 over ALL finite column arrays. publicAnchor_value proves the chosen anchor's bytes equal the view's publicInput.pubBytes; the constant zero column array is used only to witness that public address's membership. It is not used to simulate a chosen private witness.

The candidate preserves the full semantic publication, replay, terminal tags, retry exhaustion and successful attempt index. It works with identity publish0 on the entire Publication type: no Fintype instance on that raw type is required. The wrapper currently takes a raw event on the common oracle and raw observation, paralleling baselineInput62's event form. Arbitrary TwoPhase observer/observation-carrier transport remains unfinished; this definition is not the requested simulated headline theorem.

The following new results compile and have audited standard axioms only:

| Source / main result | Exact scope |
| --- | --- |
| V1FieldKernel.field_expect_delta | Eliminates the challenge-carrier label from publicLawT at a point mass, leaving an expectation on one issued public record and field records. No validity premise, even for an empty equation support. |
| V1AttemptKernel.attemptLaw_kernel | Exact atom-wise factorization of attemptLaw32 into an average of publicAttemptKernel: issued record, sampler-failure scalar, environment, gate values and field-record publisher. |
| V1ReplayTC / V1PublicTC.publicTC_joint_law | ONE joint law for decodeControl40, the complete decodePublic40 scanner list, and all 115 transcript answers. Uses a fixed public coordinate footprint, conditional on CoversReplayTC. Separate marginal laws would not suffice. |
| V1PublicationFootprint.pubOf50_congr | All publication tree and salt reads are in a finite list determined solely by public query positions. |
| V1ReplayFootprint.fullPublication_congr / replaySlots_public | The entire publication AND replay factor through fullPublicationSlots qs. Includes roots, salts, leaves/siblings, parent replay coordinates and both head reads. No witness, field-record or tree-answer value enters the footprint. |
| V1TRCoordinates.tr_algorithm_law | Exact restriction of a uniform TR table to a finite covered footprint; repeated coordinates remain correlated. |
| V1PublicPublicationLaw.publishX_public_law | The actual publisher's full output law equals publicPublication on public finite tapes, conditional on explicit TC and query-dependent TR coverage. |
| V1CallExpectation.expect_callLaw / callExpectation_map | Exact expectation form of the existing retry law and outcome-map transport through every retry. Allows raw full-publication outputs without pretending they form a Fintype. |

The footprint follows the selected pin: 22 openings, tree height 18, transcript length 115 and the offsets in pubOf50/replayLogX. Parent paths are handled by symbolic recursion, not normalization of concrete trees. Related dependency lemmas already exist in AspisPrivacyCertificate63_70b-e; neither those nor the new footprint equalities establish a path's reachability.

## A: dependency finding retained

DEPENDENCY.md was committed before the first v1close compile. The unrestricted interface admits a guard closing over a secret; sourceGates32/gates42 reads s.arith4.extraMaskOk and render32 preserves its refusal/publication decision. V1Dependency supplies the pure rendering example, and the audit retains the accepted twenty-premise headline application. This refutes the unrestricted public-only description. It does not assert Payment.earlyGuard reads pre columns.

The second accepted control closes publish0 over a bit. That is an external argument, not a call-record field. No fixed-Aspis leaking execution is asserted. The noRole/oneRole control shows that absent/present role coordinates can change decoder values; it is not itself an Aspis execution.

## B: remaining obligations and hypothesis boundary

PublicView contains publicInput, the public call variant and the separately named WalletLocalState with availability, initial store and history. WalletLocalState is call-start wallet data, not on-chain public information. The view contains no witness bytes, pre columns, original coins, callbacks or source role cover.

Round 1's completed normalization, address carriers, public J law and initial-terminal baseline are reused unchanged. In particular, publicI52_canonical_total discharges raw data/allocation normalization from the headline's existing totality premises; canonicalCall_native preserves the full native publication and replay; joint42_public_law includes the sampler failure atom; baseline_public_terminal handles initial entropy/reservation failure exactly.

The new law assumptions are deliberately NOT claimed as discharged:

* CoversReplayTC p means every coordinate in replayTCPositions belongs to indexCover33 p. replayTCPositions is the TC-filtered union of reads40 and the 115 transcriptCoordinateX positions.
* CoversTR p Q means every q in Q belongs to indexCover33 p, with both not tcIndex33 q and not jIndex33 q. Here Q is publicTRPositions of the decoded public query list, obtained from fullPublicationSlots.
* The generic TR algorithm theorem also assumes agreement on Q determines its output. fullPublication_congr discharges that algorithmic dependence for the actual publisher; it does NOT discharge coordinate coverage.

No proof yet derives the needed visible-law invariance from the original twenty premises. A public early guard which always refuses may leave later coordinates uncovered but unobservable, so unconditional full coverage is stronger than needed. The next proof must split these branches or otherwise prove invariance only where coordinates affect the observation. Public entry/precheck gives the prior J/early-coordinate results, not every later coordinate. Existing reads40_cover assumes a reached Stage27 and Glob38; it does not provide existence of such a path.

After that semantic step, compose the atom kernel with arbitrary expectations, decode finitePublishX on its image, and apply the retry-expectation transport to identify baselineInput62 with simLaw. Whole-call baseline normalization and lossless common observation encoding are also still required. The common oracle types and injective address maps alone do not transport arbitrary two-phase observers. The ms-carriers result was read again: its public theorem still assumes BaselinePublic and does not discharge this lane's obligation. No new objects from that branch were imported.

HYPOTHESES.md states all twenty original premises, their model discharges and runtime limits. The compiled candidate adds no coverage fields to PublicView and no coverage premise to a headline. The three original platform/library propositions remain I1.PlatformWord64, I2.StdRangeInclusiveContains and I3.StdU16TrailingZerosAdopted16Nov. A SHARED wallet law is required for two witnesses; two independent product/min-entropy premises do not imply their distributions are equal.

## C: requested headlines remain open

V1TwoWitnessCore.two_witness_acceptance_triangle and its 100-bit arithmetic corollary remain compiled and reused. They assume two bounds against ONE common baseline. privacy_one_spend_two_witness, its requested full 100-bit form, and privacy_one_spend_simulated have not been supplied without proof. No theorem conditional on baseline equality has been renamed as the requested result. Consequently there are no claimed axioms audits for those absent declarations.

## D: fixed protocol and controls retained

V1FullPublication.real_payment_full_privacy and real_payment_full_privacy_100 fix Native.g, Payment.terminal, all three Payment guards, geometry, the allocation model, wallet law and fixed call. fullPublish retains the entire semantic Publication, with compiled decoding on actual modeled support including native observations. These still compare against baselineInput62. Their finite publication support is that of ONE fixed payment, not the public family support required for B/C.

FIXED-PROTOCOL.md cites every binding. V1FixedControls rejects both exact old leak controls at shared-function bindings: a publication or guard changing between witnesses cannot equal one fixed protocol function. equal_view_does_not_fix_guard explains why equal PublicView alone is insufficient. All these unchanged controls and fixed-instance proofs are reused, not recompiled. Integration with the eventual B/C statement remains residual. Runtime/refinement finding C1 is not closed.

## E: source closure, not a completed release replay

The selected closure at Lean-source revision 4d4fe6427f297f970a23588c70cadcb6038d9a58 is:

    Selected import closure: 4455 modules
    MISSING: 0
    AMBIGUOUS on selected module path: 0; stale selection hashes: 0

CLOSURE.tsv and dependency-first REPLAY-ORDER.tsv select one source per module through the published SELECTION.tsv plus audit/lane sources. The root is evidence/v1close-20261130/lean/V1Round2Axioms.lean, importing V1Round1Axioms and V1Simulator's new chain. Every manifest source/hash is present in that commit.

Official checker command: `python3 /Users/dominic/aspis-streamb-infra/closure-check.py 4d4fe6427f2 evidence/v1close-20261130/lean/V1Round2Axioms.lean`. Exit 3; its three summary lines are:

    commit 4d4fe6427f2: roots 1, closure modules found 4427
    MISSING from the commit: 0
    AMBIGUOUS (more than one copy): 4

The same four archival collisions are BinMerkle32Path, BinMerkleNodeCodec, EmptyRoots and Occupancy. The selected path uses the first two from evidence/aspis-extraction-20261112/x6-ported-src and the latter two from evidence/pv-i1-20261117/lean. Namespaced R0P.EmptyRoots/R0P.Occupancy are distinct modules. No archival or selected source was changed/deleted. LEAD TO CONFIRM the existing published selection binding; work continues under the binding used by the compiler.

The empty-project-object replay has NOT been launched because B/C are not green. tools/clean_replay.py remains prepared and Python-syntax checked, with runtime untested. It checks source hashes, excludes project cache objects, admits one 5G/6G/no-swap scope, checks disk/reservations and stops on failure or a ten-minute target timeout. Archive every manifest source and run it ONCE after the semantic proof and focused targets finish. Cached development compiles and a manifest do not satisfy E.

## Compiles, axioms and resources

LEDGER.tsv has 79 actual Lean invocations: 40 successes and 39 failed elaboration attempts. All 40 current Lean source hashes match successful receipts. Round 2 used 22 compiles: 11 successful current files (10 modules plus the audit root), 11 failed elaborations; no unchanged successful target or regression was repeated. j058 failed before Lean because a sparse-checkout add had not staged its source; no compile is charged. ATTEMPTS.md records every failure and its isolated replacement. The final status tool now uses only read-only grep, creating no additional build scope.

j080 audits all 39 new declarations (including the simulator definitions) on 4d4fe6427f2: exit 0, wall 10.87 seconds, peak RSS 4,802,992 KiB, swap 0. All use only propext, Classical.choice and Quot.sound, or subsets. Reusing j024/j057 gives 136 audited declarations in AXIOMS.tsv. No authored source adds sorry, native_decide or an axiom; failed-elaboration diagnostic axioms are excluded from the successful ledger.

The older fixed-payment results retain only their already named translated-library constants: alloc.collections.TryReserveError; alloc.vec.Vec.dedup/reserve/try_reserve_exact; core.num.U16.count_ones/trailing_zeros; core.num.U32.reverse_bits; core.ops.range.RangeInclusive.contains; core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual; core.option.Option.Insts.CoreOpsTry_traitTry.branch; core.slice.Slice.sort_unstable. These inherited dependencies do not establish runtime behavior.

All compiles ran in project-offloads/codex-pv-v1close/, through turn.sh-admitted MemoryHigh=5G, MemoryMax=6G, MemorySwapMax=0 scopes, after the 64 GiB free-disk check. At most two compile scopes were launched together. LEAN_PATH order: lane objects; audit lane objects; unified-20261126/objects; pinned package roots for Cli, batteries, Qq, aesop, proofwidgets, importGraph, LeanSearchClient, plausible, mathlib; pinned x20/aeneas-objs. Exact command template in tools/host_probe.py: lake env env LEAN_PATH=<ordered roots> lean --root=<revision evidence lean> -j1 -M5000 -DElab.async=false -o <lane object> <target>, under /usr/bin/time and a 120-second timeout. Each exact target, status, wall time, RSS, swap, revision and source hash is in the ledger.

Round 2 peak RSS is 4,802,992 KiB; no timeout or memory kill occurred. Aggregate peak across all rounds remains 5,120,584 KiB, with total reported swap zero. Earlier j017's memory failure and j043's timeout/replacement remain recorded; neither was repeated unchanged or with a larger cap. No scope remains running.

Everything remains under evidence/v1close-20261130/. No selected source, emission, program, wallet or key was changed. No push occurred. The external V1CLOSE-RESULT.md is a byte-for-byte mirror. Continue with the explicit semantic coverage and baseline/observer transport targets in CONTINUE.md.
