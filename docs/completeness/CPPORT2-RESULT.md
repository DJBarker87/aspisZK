DONE (port only, nothing established) | 22 of 22 modules compiled in a new root (21 CpAlign alignment modules from archive wip/privacy/cp-link bd8b060fd08 + 1 new lemma module), 0 left out, 14 of 14 CpAlign files already in the tree unchanged at the source | statement changes: 4 theorems, hypotheses removed only | file-wide time limits: 0 (18 modules clean at default, 4 with scoped limits on 5 declarations) | env SINGLE_ENVIRONMENT_CPPORT2_OK | axioms: 16 of 16 declarations, 0 sorryAx / ofReduceBool / trustCompiler | table rows 95 -> 117, relmap 0 failures

# CPPORT2: second port of the completeness link alignment modules

Tree revision at start 40a95db7eb4 (branch codex/cp-port2-20261208). Source commit bd8b060fd08, directory evidence/r2l-pin3-20261202/lean-cp/ (nothing newer taken). No new mathematics except the one lemma in section 4. A port is a recompile against the current tree; none of these modules is a release headline.

## 1. What was found and ported
- 35 CpAlign*.lean at bd8b060fd08. 14 already in the tree: `git diff 7bd251e73bf bd8b060fd08` (first-port source) is empty for each, so no source change to re-apply (case 1(b): none).
- 21 missing, all ported (names as in the commit): CircleRows, ModelBytes, ModelOpen, ModelOpenA, ModelOpenA0, ModelOpenB, ModelOpenHelpers, ModelOpenPre, ModelSem, ModelSemA, ModelSemHelpers, OpeningFold, SemInterp, SemMask, SemRounds, Stage24Codecs, Stage24Pre, Stage24Pub, TerminalBridge, TranscriptSeq, ZeroPadAccept (two more than the brief's list: ModelOpenA0, ModelOpenPre).
- Non-CpAlign imports of these files (PlatformWord, CpVerifMain, CpVerifTerminal, CpLinkPole, CpLinkCircle, R2LRepairJoinEvents, G37WalletLinkNamed, G37CompilerChecks, AspisSemanticPublicProjection, AspisHonestTransitionW11, AspisHonestIdentifyW6, AspisHonestExplicitAcceptW17): all already in the tree; none missing.
- Plus new `CpAlignFoldedPadEq.lean` (section 4). Files are in proofs/completeness/real-prover-link/ (now 117 .lean files).

## 2. Edits (kinds and counts)
- File-wide `set_option maxHeartbeats` / `maxRecDepth` removed: 20 files (all 21 sources but TranscriptSeq, which had none), 40 lines. Kept: `autoImplicit false`, and `backward.isDefEq.respectTransparency` lines where the source had them.
- Scoped limits added: 5 declarations in 4 files (section 3).
- Removed hypotheses (see below): 2 in each of 4 theorems. Edit count: 4 signatures, 4 call sites.
- Proof-internal repair, 1: `CpAlignZeroPadAccept.explicit_accept_ks23_zeroPad`, the first function argument of `oOf_setFolded_payloads_eq` (line 374) changed from `root2OfN ... (HonestWordPacking.folded (vRuleOfR ...))` to `root2OfN ... (HonestFoldedPadded.foldedPadded (vRuleOfR ...))`, as in the tree's `AspisHonestExplicitAcceptW17`. Cause: the tree's `openRuleOfR` was changed to `foldedPadded` in G39; the old text made Lean unify `folded` against `foldedPadded` by unfolding (whnf timeout, still failing at 1.2M heartbeats, 62 s). After the change the theorem compiles at default limits in 5 s. Statement unchanged.
- Imports: no edit needed (module names are unchanged).

## 3. Statement changes (hypothesis types that no longer exist in the new translation; same removal as the first port made for CpTrace/CpAlign)
- `CpAlign.compile_transfer_publicPre_and_consistent` (CpAlignStage24Pub): before `(optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22) (ContractMap ...) ...`; after the same without those two. Conclusion unchanged. The call `compile_transfer_checks optU32 andT p ...` became `compile_transfer_checks p ...` (the tree's G37 theorem has no such arguments).
- `CpAlign.compile_withdrawal_publicPre_and_consistent`: same, with `andW : I1.StdFeeAndThenWithdrawal22`.
- `CpAlign.stage24_client_self_verify_ok_transfer` and `..._withdrawal` (CpAlignStage24Pre): the same two hypotheses removed and the calls updated. No other statement differs from bd8b060fd08.

## 4. Time limits per file (file-wide raises: none left in the 21 ported files)
- Clean at default (18): CircleRows, ModelBytes, ModelOpen, ModelOpenA, ModelOpenA0, ModelOpenB, ModelOpenHelpers, ModelOpenPre, ModelSemA, OpeningFold, SemInterp, SemRounds, Stage24Pre, Stage24Pub, TerminalBridge, TranscriptSeq, ZeroPadAccept, FoldedPadEq.
- Scoped: SemMask `selectedMaskPolynomial_eval_zero_eq_maskValue` heartbeats 800000 (400000 failed); SemMask `honestMaskFn_eq_pvG_w` heartbeats 800000 (400000 failed); Stage24Codecs `x1_encode_afterstate_ok_of_canon` recursion 4096 (2048 failed); ModelSemHelpers `sumcheck_loop_eq_chalAt` heartbeats 400000 and recursion 2048; ModelSem `model_sem_circle_aligned` heartbeats 400000.
- The 14 CpAlign files already in the tree were not recompiled; all still carry a file-wide raise: C1Encode, Composed, EmittedBase, EmittedRun, FrontOpenings, Header, HelperC2, MerkleTrees, NoTerm, NoTermAbstract, Precheck, PreludeCoins, SlicerPVSim, Transcript.

## 5. New lemma (compiled, second attempt; first failed only on a missing `open AspisR1`)
`CpAlignFoldedPadEq.lean` imports CpAlignOpeningFold and AspisHonestFoldedPadded: `CpAlign.foldedZeroPad_eq_foldedPadded (w) (leaf : Nat) : foldedZeroPad w leaf = AspisRefine.HonestFoldedPadded.foldedPadded w leaf` (cases on `leaf < 65536`, `foldedZeroPad_eq_folded_of_lt`, `foldedPadded_of_lt` / `_of_ge`) and `foldedZeroPad_fun_eq_foldedPadded (w) : foldedZeroPad w = foldedPadded w`. Axioms: propext, Classical.choice, Quot.sound only. CpAlignZeroPadAccept is carried as is; the switch of its final theorem to the tree's acceptance theorem is not done.

## 6. Receipts (BUILD_USER@BUILD_HOST, lane_run.py revision 7, format pin3, 6G/8G, -M7000, swap 0, one compile at a time, source revision cp-port2-40a95db7eb4 = tree 40a95db7eb4 plus this port)
- Root: OFFLOADS/codex-pv-cpport2-20261208/objects, first line of tools/cpport/cpport2_paths.txt. 22 objects, sealed; docs/completeness/cpport2/CPPORT2-SHA256SUMS.txt; SHA256SUMS file sha256 f4af7ff5320a1f33904e3188f8ad03770cae74ecf5fe55407642bf3a7ae533d7.
- Final exit-0 compiles: 22 of 22, max wall 54.9 s (SemMask), max peak RSS 6,535,188 KiB (TerminalBridge), swap 0. Full ledger (36 rows incl. 13 failing intermediate attempts, each followed by a source change; none rerun unchanged, none killed by memory): docs/completeness/cpport2/CPPORT2-LEDGER.tsv.
- Failed attempts and fixes: SemMask and Stage24Codecs (limits), Stage24Pub (removed hypotheses), ZeroPadAccept (5 attempts: default, 400000, 800000, 1200000, 1200000 with recursion 4096: all timeouts; fixed by the argument change in section 2), ModelSemHelpers (limits), ModelSem (limit), FoldedPadEq (missing open).
- Tree files byte-identical to the host sources (22 of 22 sha256). Host free disk 91 GiB after (floor 66).
- Environment (tools/cpport/cpport2_env_check.py, docs/completeness/cpport2/CPPORT2-ENV-CHECK.txt): OWN_OBJECTS=22, TRANSITIVE_TOTAL=7743, all 22 loaded from the own root, 0 foreign objects in the own root, ProverAspis.* 4 of 4 from the pinrep default root with sha match, STALE_CROSS_ROOT_EDGES=0, STALE_PROVER_CONE_OBJECTS=0 (no object of the old prover translation reachable), UNKNOWN_IMPORT_METADATA=0, G39-changed modules from the G39 root 0 violations, VERDICT=SINGLE_ENVIRONMENT_CPPORT2_OK.
- Axiom audit (lane_run.py audit, 3.22 s, 6,433,628 KiB, exit 0 of the process; runner verdict ok=False only because its allowlist excludes translated externals): 16 of 16 declarations present, 0 sorryAx / ofReduceBool / trustCompiler. Declarations: model_sem_aligned_of_stage27, model_open_aligned_of_stage27, front_openings_eq_of_modelOpenAligned, merged_slots_eq_of_modelOpenAligned, not_leafDupColl_honestStoredRoots, explicit_accept_ks23_zeroPad, honestTermFn_eq_sourceTerminal_closed, foldedZeroPad_eq_foldedPadded, foldedZeroPad_fun_eq_foldedPadded, x1_encode_{transfer,withdrawal}_public_ok (Codecs), compile_{transfer,withdrawal}_publicPre_and_consistent and absPublic_trPublic_of_public_bytes (Pub), stage24_client_self_verify_ok_{transfer,withdrawal} (Pre). Standard axioms only: not_leafDupColl_honestStoredRoots, both padding lemmas, x1_encode_*_public_ok, absPublic_trPublic_of_public_bytes. The other 10 carry 3 to 37 non-standard names (stage24_client_self_verify_ok_* 37, the most); all 37 distinct names are translated Rust library or host functions (AspisX1.*, core.*, alloc.*, BoxArray/Pair/Slice trait instances, aspis_prover.host_hashv, solana_pubkey.Pubkey), assumed behaviour, not proved. Detail: CPPORT2-AXIOMS.json.
- Tables: build/proofs/selection/SELECTION-COMPLETENESS-LINK.tsv 95 -> 117 rows (script tools/cpport/make_selection_table.py, 22 new rows with commit bd8b060fd08 or "new module"; 0 old row hashes changed). `tools/relmap/relmap.py --check`: Failures 0. `docs/completeness/completeness_rows.py check`: 27 of 27, 0 mismatches. Host-identifier scan of all added files: 0 hits.

## 7. Not ported / not shown
- Nothing found was left out. Not changed: README.md of real-prover-link (still describes the 95-module set), the 14 earlier CpAlign files, CpAlignZeroPadAccept's use of its own `foldedZeroPad`.
- Not shown: that the hypotheses of these theorems are discharged; that the accepted-wire statement is joined to the tree's acceptance theorem; anything beyond compilation against the current tree.

# Follow-up (second step of cp-port2: the 14 earlier CpAlign files, the other file-wide limits, README)

Tree start ce16a1882bb. Root: a NEW root OFFLOADS/codex-pv-cpport2b-20261208/objects, first line of tools/cpport/cpport2b_paths.txt (the sealed root of the first step is untouched and second on the path). Runner and caps as in section 6; one compile at a time; no exit 134, no cap hit, no unchanged rerun, no file restored.

## A. The 14 earlier CpAlign files: file-wide limits removed
Statements unchanged: the diff is only the removed `set_option` lines (28), the scoped `set_option ... in` lines and one-line comments.
- Clean at default (12): Composed, EmittedBase, EmittedRun, FrontOpenings, Header, HelperC2, MerkleTrees, NoTerm, NoTermAbstract, Precheck, PreludeCoins, Transcript (earlier file-wide values were 400000 to 1200000 heartbeats and recursion 4096).
- Scoped (2 files, 3 declarations), recursion 2048 each (the smallest tier; the heartbeat limit was not needed): SlicerPVSim `balanceAt_allInactive_eq_g32` and `rustMaskedTrace_eq_columnsAt23_base`; C1Encode `circleEval_eq_initialP0_add_y_initialP1`. Without the limit each fails with "maximum recursion depth" at default.
- Failed: none. Intermediate failures: SlicerPVSim (1) and C1Encode (1), each followed by a source change.
- Dependents recompiled in dependency order into the new root: 20 of 20 (every module in the folder that imports an edited file directly or transitively: ModelBytes, ModelOpen, ModelOpenA, ModelOpenA0, ModelOpenB, ModelOpenHelpers, ModelOpenPre, ModelSem, ModelSemA, ModelSemHelpers, OpeningFold, SemInterp, SemMask, SemRounds, TerminalBridge, TranscriptSeq, ZeroPadAccept, CircleRows, FoldedPadEq, Stage24Pre), sources unchanged, all exit 0 (max wall 54.2 s SemMask, max peak RSS 6,605,136 KiB TerminalBridge, swap 0). New root: 34 objects (14 edited + 20 dependents), sealed, SHA256SUMS sha256 8deef24060f2352718229cb87a00eb3fa71335ec310cac8a550e57f327fa74ec. Stage24Codecs and Stage24Pub do not depend on an edited file and stay in the root of the first step.
- Ledger: docs/completeness/cpport2/CPPORT2B-LEDGER.tsv (37 rows, 2 failing).
- Environment (tools/cpport/cpport2b_env_check.py; CPPORT2B-ENV-CHECK.txt): OWN_OBJECTS=34, TRANSITIVE_TOTAL=7748, all 34 from the new root, ProverAspis.* 4 of 4 from the pinrep default root with sha match, STALE_CROSS_ROOT_EDGES=0, STALE_PROVER_CONE_OBJECTS=0, UNKNOWN_IMPORT_METADATA=0, G39 checks 0, VERDICT=SINGLE_ENVIRONMENT_CPPORT2B_OK.
- Axiom audit again in the new root, 23 declarations (the 16 of section 6 plus the 7 CpAlign declarations of the first port: the two `_aligned` composed theorems, honestCall21_outcome_unconditional, c1Leaf23_eq_encodeC1, root0_eq_of_slicerOfPVSim, encodeC223_eq_encodeC2, root1_eq_of_slicerOfPVSim): 23 of 23 present, 0 sorryAx / ofReduceBool / trustCompiler, 51 distinct non-standard names, all translated Rust library or host functions (AspisX1, core, alloc, Array, BoxArray, Pair, Slice, aspis_prover.host_hashv, getrandom_1, solana_pubkey, zeroize); runner ok=False only for that reason. CPPORT2B-AXIOMS.json.
- Table: SELECTION-COMPLETENESS-LINK.tsv still 117 rows; 14 sha256 values refreshed (the edited files), 0 others changed. relmap --check: Failures 0. completeness_rows.py check: 27 of 27, 0 mismatches. Host-identifier scan of added and changed files: 0 hits.

## B. Other modules with a file-wide limit (listed, not edited)
65 files, 123 lines (no CpAlign file is left). Heartbeats: 29 at 800000, 2 at 1000000, 33 at 1200000, 1 at 1600000 (AspisRefusalTransportFinal). Files with maxHeartbeats ABOVE 1000000: 34. Recursion depth: 21 at 4096, 35 at 8192, 2 at 16384; above 4096: 37 lines.

| file | option | value |
|---|---|---|
| AspisRefusalTransportCircle.lean | maxHeartbeats | 800000 |
| AspisRefusalTransportFinal.lean | maxHeartbeats | 1600000 |
| AspisRefusalTransportGeneric.lean | maxHeartbeats | 800000 |
| AspisRefusalTransportLaw.lean | maxHeartbeats | 1200000 |
| AspisRefusalTransportSamplers.lean | maxHeartbeats | 1200000 |
| CpLinkCircle.lean | maxHeartbeats | 800000 |
| CpLinkCircle.lean | maxRecDepth | 8192 |
| CpLinkComposed.lean | maxHeartbeats | 800000 |
| CpLinkComposed.lean | maxRecDepth | 8192 |
| CpLinkComposedFinal.lean | maxHeartbeats | 800000 |
| CpLinkComposedFinal.lean | maxRecDepth | 8192 |
| CpLinkComposedG36.lean | maxHeartbeats | 800000 |
| CpLinkComposedG36.lean | maxRecDepth | 8192 |
| CpLinkG37bBridge.lean | maxHeartbeats | 800000 |
| CpLinkG37bBridge.lean | maxRecDepth | 4096 |
| CpLinkPackEmitted.lean | maxHeartbeats | 800000 |
| CpLinkPackEmitted.lean | maxRecDepth | 4096 |
| CpLinkPackEmitted2.lean | maxHeartbeats | 1200000 |
| CpLinkPackEmitted2.lean | maxRecDepth | 4096 |
| CpLinkPackFull.lean | maxHeartbeats | 800000 |
| CpLinkPackFull.lean | maxRecDepth | 4096 |
| CpLinkPackMerge.lean | maxHeartbeats | 800000 |
| CpLinkPackRounds.lean | maxHeartbeats | 800000 |
| CpLinkPackRounds.lean | maxRecDepth | 4096 |
| CpLinkPackSumcheck.lean | maxHeartbeats | 800000 |
| CpLinkPole.lean | maxHeartbeats | 800000 |
| CpLinkPole.lean | maxRecDepth | 16384 |
| CpLinkPublication.lean | maxHeartbeats | 800000 |
| CpLinkPublication.lean | maxRecDepth | 4096 |
| CpLinkRefusal.lean | maxHeartbeats | 800000 |
| CpLinkRefusal.lean | maxRecDepth | 16384 |
| CpLinkRefusalCore.lean | maxHeartbeats | 800000 |
| CpLinkRefusalCore.lean | maxRecDepth | 8192 |
| CpLinkRefusalCore2.lean | maxHeartbeats | 800000 |
| CpLinkRefusalCore2.lean | maxRecDepth | 8192 |
| CpLinkRefusalEmitted.lean | maxHeartbeats | 800000 |
| CpLinkRefusalEmitted.lean | maxRecDepth | 8192 |
| CpLinkSafety.lean | maxHeartbeats | 800000 |
| CpLinkSafety.lean | maxRecDepth | 4096 |
| CpLinkSafetyX1V2.lean | maxHeartbeats | 1000000 |
| CpLinkSafetyX1V2.lean | maxRecDepth | 8192 |
| CpLinkSafetyX1V3.lean | maxHeartbeats | 1200000 |
| CpLinkSafetyX1V3.lean | maxRecDepth | 8192 |
| CpLinkVerifyBaseLanes.lean | maxHeartbeats | 1200000 |
| CpLinkVerifyBaseLanes.lean | maxRecDepth | 8192 |
| CpLinkVerifyBridge.lean | maxHeartbeats | 1000000 |
| CpLinkVerifyBridge.lean | maxRecDepth | 8192 |
| CpLinkVerifyCoeffs.lean | maxHeartbeats | 1200000 |
| CpLinkVerifyCoeffs.lean | maxRecDepth | 8192 |
| CpLinkVerifyFieldBridge.lean | maxHeartbeats | 800000 |
| CpLinkVerifyFieldBridge.lean | maxRecDepth | 4096 |
| CpLinkVerifyFinalChecks.lean | maxHeartbeats | 800000 |
| CpLinkVerifyFinalChecks.lean | maxRecDepth | 4096 |
| CpLinkVerifyFinalParts.lean | maxHeartbeats | 800000 |
| CpLinkVerifyFinalParts.lean | maxRecDepth | 4096 |
| CpLinkVerifyLift.lean | maxHeartbeats | 1200000 |
| CpLinkVerifyLift.lean | maxRecDepth | 4096 |
| CpLinkVerifyPrepare.lean | maxHeartbeats | 1200000 |
| CpLinkVerifyPrepare.lean | maxRecDepth | 8192 |
| CpLinkVerifyQueryWeight.lean | maxHeartbeats | 800000 |
| CpLinkVerifyQueryWeight.lean | maxRecDepth | 4096 |
| CpLinkVerifySecondFold.lean | maxHeartbeats | 1200000 |
| CpLinkVerifySecondFold.lean | maxRecDepth | 8192 |
| CpLinkVerifySemantic.lean | maxHeartbeats | 1200000 |
| CpLinkVerifySemantic.lean | maxRecDepth | 8192 |
| CpLinkVerifyWeightsMle.lean | maxHeartbeats | 800000 |
| CpLinkVerifyWeightsMle.lean | maxRecDepth | 4096 |
| CpLinkVerifyWeightsNew.lean | maxHeartbeats | 800000 |
| CpLinkVerifyWeightsNew.lean | maxRecDepth | 4096 |
| CpRowsCircle.lean | maxHeartbeats | 1200000 |
| CpRowsCircle.lean | maxRecDepth | 8192 |
| CpRowsDerivations.lean | maxHeartbeats | 800000 |
| CpRowsDerivations.lean | maxRecDepth | 8192 |
| CpRowsMain.lean | maxHeartbeats | 1200000 |
| CpRowsMain.lean | maxRecDepth | 8192 |
| CpRowsPrepare.lean | maxHeartbeats | 1200000 |
| CpRowsPrepare.lean | maxRecDepth | 8192 |
| CpRowsSemantic.lean | maxHeartbeats | 1200000 |
| CpRowsSemantic.lean | maxRecDepth | 8192 |
| CpTraceAuxPath.lean | maxHeartbeats | 800000 |
| CpTraceAuxPath.lean | maxRecDepth | 4096 |
| CpTraceBlocks.lean | maxHeartbeats | 1200000 |
| CpTraceBlocks.lean | maxRecDepth | 4096 |
| CpTraceCoins.lean | maxHeartbeats | 1200000 |
| CpTraceCoins.lean | maxRecDepth | 4096 |
| CpTraceComposed.lean | maxHeartbeats | 1200000 |
| CpTraceComposed.lean | maxRecDepth | 4096 |
| CpTracePack.lean | maxHeartbeats | 1200000 |
| CpTracePack.lean | maxRecDepth | 4096 |
| CpTracePoseidon.lean | maxHeartbeats | 800000 |
| CpTracePoseidon.lean | maxRecDepth | 4096 |
| CpVerifMain.lean | maxHeartbeats | 1200000 |
| CpVerifMain.lean | maxRecDepth | 8192 |
| CpVerifReverseFinal.lean | maxHeartbeats | 1200000 |
| CpVerifReverseFinal.lean | maxRecDepth | 8192 |
| CpVerifReverseFold.lean | maxHeartbeats | 1200000 |
| CpVerifReverseFold.lean | maxRecDepth | 8192 |
| CpVerifReverseLift.lean | maxHeartbeats | 1200000 |
| CpVerifReverseLift.lean | maxRecDepth | 8192 |
| CpVerifReversePrepare.lean | maxHeartbeats | 1200000 |
| CpVerifReversePrepare.lean | maxRecDepth | 8192 |
| CpVerifReverseSemantic.lean | maxHeartbeats | 1200000 |
| CpVerifReverseSemantic.lean | maxRecDepth | 8192 |
| CpVerifReverseWeights.lean | maxHeartbeats | 1200000 |
| CpVerifReverseWeights.lean | maxRecDepth | 8192 |
| CpVerifReverseWire.lean | maxHeartbeats | 1200000 |
| CpVerifReverseWire.lean | maxRecDepth | 8192 |
| CpVerifTermCopy.lean | maxHeartbeats | 1200000 |
| CpVerifTermCopy.lean | maxRecDepth | 8192 |
| CpVerifTermField.lean | maxHeartbeats | 800000 |
| CpVerifTermField.lean | maxRecDepth | 4096 |
| CpVerifTerminal.lean | maxHeartbeats | 1200000 |
| CpVerifTerminal.lean | maxRecDepth | 8192 |
| CpVerifTermPacked.lean | maxHeartbeats | 1200000 |
| CpVerifTermPacked.lean | maxRecDepth | 8192 |
| CpVerifTermPackedA.lean | maxHeartbeats | 1200000 |
| CpVerifTermPackedA.lean | maxRecDepth | 8192 |
| CpVerifTermPackedB.lean | maxHeartbeats | 1200000 |
| CpVerifTermPackedB.lean | maxRecDepth | 8192 |
| CpVerifTermPoseidonA.lean | maxHeartbeats | 1200000 |
| CpVerifTermPoseidonA.lean | maxRecDepth | 8192 |
| CpVerifTermPoseidonB.lean | maxHeartbeats | 1200000 |
| CpVerifTermPoseidonB.lean | maxRecDepth | 8192 |

## C. README
proofs/completeness/real-prover-link/README.md: module count 117 and a paragraph on the second port (alignment stated as NOT finished).

# Third step (the five files of the last stage)

Source commit 066be3a8546 (nothing newer), tree start f448984b5c6. `git diff bd8b060fd08..066be3a8546` over evidence/r2l-pin3-20261202/lean-cp/ shows exactly the 5 new files (CpAlignStage24Weights, Query, Vecs, Core, CpAlignStage24); no file ported earlier changed at the source. Root: OFFLOADS/codex-pv-cpport2c-20261208/objects, first line of tools/cpport/cpport2c_paths.txt (then the lines of cpport2b_paths.txt). Runner and caps as before; one compile at a time.

- Ported: 5 of 5, all exit 0. Max wall 72.6 s (Weights), max peak RSS 6,513,048 KiB (CpAlignStage24, the file that was aborted at the source), swap 0. No exit 134, no cap hit. Ledger (11 rows, 6 failing intermediate attempts, each followed by a source change): CPPORT2C-LEDGER.tsv. Tree files byte-identical to the host sources (5 of 5 sha256).
- Statement changes: `stage24_pack_and_verify_transfer` and `stage24_pack_and_verify_withdrawal` (CpAlignStage24): before `(optU32 : I1.StdOptionEqU32) (andT : I1.StdFeeAndThenTransfer22)` (withdrawal: `(andW : I1.StdFeeAndThenWithdrawal22)`) among the hypotheses; after, removed; the calls `compile_transfer_publicPre_and_consistent optU32 andT ContractMap ...` and the withdrawal counterpart lost those arguments. Conclusions unchanged. Those library statements no longer exist in the new translation. No other statement differs.
- Time limits: no file-wide limit kept. Clean at default: Vecs, Core, CpAlignStage24. Scoped: Weights `pa_dual_raw_loop0_refines` heartbeats 400000; Weights `pa_dual_raw_eq_weightsComputedParts` heartbeats 1200000 (400000 and 800000 failed with whnf / simp timeouts; the largest tier); Query `pa_accum_basis_refines` recursion 2048; Query `pa_update_residue_row_refines` heartbeats 800000 (400000 failed). The source had 1200000 / 4096 (Weights, Query, Vecs) and 800000 / 4096 (Core, Stage24) file-wide, plus `backward.isDefEq.respectTransparency false` which is kept.
- Environment (tools/cpport/cpport2c_env_check.py; CPPORT2C-ENV-CHECK.txt): OWN_OBJECTS=5, TRANSITIVE_TOTAL=7746, all 5 from the new root, ProverAspis.* 4 of 4 from the pinrep default root with sha match, STALE_CROSS_ROOT_EDGES=0, STALE_PROVER_CONE_OBJECTS=0 (no old-prover object reachable), UNKNOWN_IMPORT_METADATA=0, G39 checks 0, VERDICT=SINGLE_ENVIRONMENT_CPPORT2C_OK. Root sealed, 5 objects, SHA256SUMS sha256 eb9619eff1269a6a4bf55068327a4f494d9c257038efcf4236fa30c6a4741554 (84 GiB free).
- Axiom audit (11 declarations, CPPORT2C-AXIOMS.json; runner exit 0, ok=False only because of the translated externals): 0 sorryAx / ofReduceBool / trustCompiler in all 11. Non-standard names: stage24_pack_and_verify_transfer and _withdrawal 38 each; _of_aligned 30; _core 29; stage24_pack_of_verified_wire 29; pa_final_sumcheck_vectors_of_model_accepts 26; pa_accumulate_weights_finish_refines 2; cert_eq_of_stageD_rounds 1; pa_final_sumcheck_vectors_loop0_refines, loop1_refines and pa_dual_raw_eq_weightsComputedParts 0 (standard axioms only). 38 distinct names in all, every one a translated Rust library or host function (AspisX1.*, core.*, alloc.*, BoxArray / Pair / Slice trait instances, aspis_prover.host_hashv, solana_pubkey.Pubkey). `stage24_cert_of_pack_abstract` is `private` and cannot be named from outside its file, so it is not audited by name; its public consumer `stage24_pack_of_verified_wire` is.
- Tables: SELECTION-COMPLETENESS-LINK.tsv 122 rows (5 new, 0 changed). relmap --check: Failures 0. completeness_rows.py check: 27 of 27, 0 mismatches. Host-identifier scan: 0 hits. README: count 122, third-step sentence (final wiring still in work; completeness not closed).

## (i) Hypotheses of `CpAlign.stage24_pack_and_verify_transfer` after the port (verbatim from CpAlignStage24.lean, up to the `let` block of the conclusion)
```
    (D : LiteralByteProtocol.Decoder)
    (X : LiteralByteProtocol.Extractor)
    (ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (ContractMap : AspisContracts.CoreArraySliceOps.arrayMap)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (ContractClone : AspisContracts.TrustedStd.rangeClone)
    (ContractOpt : AspisRefine.TransitionW11.ContractOptEqU64)
    (hAlloc : AspisBlitzRustAlloc.VerifierSevenAllocsOK)
    (hBox : AspisBlitzRustClean.ClaimsBoxOK)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hNePA : PASliceArrayNe)
    (hAny : ∀ ce,
      _root_.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        ProverAspis.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce () =
      AspisX1.core.iter.traits.iterator.Iterator.any.default
        (core.iter.traits.iterator.IteratorChunksExact Std.U8)
        AspisX1.aspis_r1_cost_probe.verifier.candidate.merkle_verdict.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8Bool
        ce ())
    (hResPA : PATryReserveExactContents)
    (hSmallPA : SmallTryReserveOkPA)
    (hSmallX1 : SmallTryReserveOkX1)
    (hBufPA : BufTryReserveOkPA)
    (hBoxPA : PABoxClaims3Ok)
    (hUnwrapPA : PAUnwrapOrElse)
    (hMapPA : PAArrayMap)
    (hClonePA : PARangeClone)
    (hOptEqPA : TerminalBridge.PAOptionEqU64)
    (hOptEqX1 : TerminalBridge.X1OptionEqU64)
    (hPairNe : StdPairNeU32)
    (hSort : StdSortUnstableU32)
    (hDedup : StdVecDedupU32)
    (entryCtx : AspisRefine.Stage2.EntryContext)
    (H : Bytes → State)
    (hd : DigestAgree ProverAspis.prover.HostSha256.Insts.Aspis_coreDigestDigest32 (AspisRefine.dig H) () ())
    (pPay : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (wPay : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestPrivateTransferWitnessV1)
    (ctxPay : ProverAspis.aspis_statement.pool_v1.payment_relation.PoolV1PaymentRelationContextV1)
    (sPay : ProverAspis.aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLiveSnapshotV1)
    (compiled : I1.Compilation)
    (hcompile : ProverAspis.aspis_statement.pool_v1.pair_forest_trace.compile_pool_v1_pair_forest_private_transfer_merged_c1_v1
      pPay wPay ctxPay sPay = ok (.Ok compiled))
    (out : alloc.vec.Vec U8)
    (hout : ProverAspis.aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes
      (I3.publicOf32 (.PrivateTransfer pPay) compiled) = ok (.Ok out))
    (pub : AspisRR.Public)
    (hpubOf : AspisRefine.Semantic.publicOfBytes (out.val.map AspisRefine.Semantic.byteAbs) = some pub)
    (htag : pub.tag = 2)
    (hpubW : SemanticPublicWire.parsePublic pub.pubBytes = some (pubOfTransfer pPay compiled))
    (c : CompiledPayment)
    (hwh : WalletHonest20 (pubOfTransfer pPay compiled) (absWitnessTransfer wPay))
    (pc : PC50) (k8 : Fin 8) (st_k : Store)
    (modelPub : PVSim.Causal.Publication)
    (q : Stage27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
          (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k) modelPub)
    (hpub_compact : HonestCompactPub modelPub
      (nodeValOfEvents ((body27 H (attemptInput27 H (attemptInput c pc) k8.val st_k)
        (attemptData7 (backbone21 (attemptInput c pc)).data k8.val st_k)).2.priorResult.priorCall.privateRun.events ++
        q.op.tree)))
    (al : ModelOpenAligned ContractMap ContractClone ContractOpt c
      (pubOfTransfer pPay compiled) (absWitnessTransfer wPay) hwh pc H D k8 st_k
      modelPub pub q hpub_compact.ops_len) :
```
Row coverage against docs/completeness/COMPLETENESS-ROWS.md (`completeness_rows.py check` still passes, 27 of 27; it checks only that the quoted texts of the document match their sources, and the document covers the two verifier-bridge theorems of CpRows, NOT the hypotheses of the Stage24 theorems, so passing says nothing about the new ones):
- Listed in the document (text quoted): hco, htz, hResPA (PATryReserveExactContents), hUnwrapPA, hMapPA, hClonePA, hOptEqPA, hNePA (PASliceArrayNe), hOptEqX1 (X1OptionEqU64), ContractNe, ContractMap, ContractAny, ContractUnwrap, ContractReserve, ContractClone, hSmallPA, hSmallX1, hBufPA, hBoxPA, hAlloc (VerifierSevenAllocsOK), hBox (ClaimsBoxOK), hd (DigestAgree).
- Listed, but in a different form: `hAny` here is the old equation between the prover and X1 `Iterator.any.default` closures; the document records it as replaced by the adopted `hAnyPA` (PAIteratorAnyChunksExactU8) plus `hAnyX1`. The Stage24 theorems still take the old form.
- NOT in the document: `ContractOpt : AspisRefine.TransitionW11.ContractOptEqU64` (def in proofs/completeness/model/AspisHonestTransitionW11.lean:33), `hPairNe : StdPairNeU32` (CpLinkPackEmitted.lean:103), `hSort : StdSortUnstableU32` and `hDedup : StdVecDedupU32` (CpLinkPackEmitted2.lean:516 and 523). These four are library or contract rows with no adopted text there.
- Not rows, not in the document: `hpub_compact : HonestCompactPub ...`, `al : ModelOpenAligned ...`, `q : Stage27 ...`, the compile / public-bytes / witness hypotheses (hcompile, hout, hpubOf, htag, hpubW, hwh) and `entryCtx : AspisRefine.Stage2.EntryContext`; these are model or execution premises of the alignment, not library rows.

## (ii) `HonestCompactPub`
Defined as a `structure ... : Prop` (16 fields: record lengths, query and opening lengths and positions, tree matches) in proofs/completeness/real-prover-link/CpTracePack.lean:374. It is proved, not only assumed, in these places: `CpAlign.honestCompactPub_of_stage27` (CpAlignEmittedBase.lean:283), abstract over any `CallInputs21`, from a `Stage27` plus width and row-bound hypotheses (`hc1_width`, `hc2_width`, `hr4_lt`, `hhigh_prior`); and `CpAlign.honestCompactPub_of_attempt_published` (CpAlignEmittedRun.lean:165), for the emitted attempt of the real compiled payment: from `hp : (eval H (attemptCode21 ...)).2.outcome = .published modelPub` it returns `∃ q ns readyRaw, HonestCompactPub modelPub (nodeValOfEvents es) ∧ ...`; also as a conjunct of CpAlignPreludeCoins and of the conclusions of CpAlignComposed (lines 174, 338). It is a hypothesis (`hpub_compact`) of `stage24_pack_and_verify_*` and of CpTraceCoins / CpTraceComposed. Caveat: the proved statement is an existential over `q`, while the Stage24 theorems take `q` and `hpub_compact` as separate hypotheses about the same `modelPub`; that these refer to the same `q` is a wiring step I did not check and did not do. The proof also needs `hp` (the model attempt publishes).

# Fourth step, part A: the composed completeness theorems (CpAlignFinalHelpers, CpAlignFinalComposed)

Source commit 689d4f836ee. `git diff 066be3a8546..689d4f836ee` over evidence/r2l-pin3-20261202/lean-cp/ shows exactly the 2 new files; no ported file changed at the source. Root OFFLOADS/codex-pv-cpport2d-20261208/objects (first line of tools/cpport/cpport2d_paths.txt, then cpport2c_paths.txt). Tree start 0de612a7005.
- Ported 2 of 2, exit 0. Helpers 5.65 s, Composed 5.24 s, peak RSS 6,537,068 KiB, swap 0; no exit 134. Ledger CPPORT2D-LEDGER.tsv (4 rows; the 2 failures were the unported first attempts, each followed by edits).
- Time limits: none needed. Both files compile at default limits; the source's file-wide 1000000 / 4096 (Helpers) and 1200000 / 4096 (Composed) are removed. `autoImplicit false` and `backward.isDefEq.respectTransparency false` are kept (the source sets both).
- Statement changes (hypotheses whose types no longer exist in the new translation, same removals as the earlier steps; each binder was checked: the compiler reports an unknown identifier for every removed type; none was removed that a callee still takes):
  - `publicChecks_sourceSemantic_transfer` / `_withdrawal` (Helpers): removed `optU32 : I1.StdOptionEqU32`, `andT : I1.StdFeeAndThenTransfer22` (withdrawal: `andW : I1.StdFeeAndThenWithdrawal22`).
  - `published_finish_and_x1_verify_transfer` / `_withdrawal` (Composed, private): removed `hopt32 : I1.StdOptionEqU32` and `andT` (withdrawal: `andW`).
  - `emitted_freshWallet_complete_and_x1_verifies_transfer` / `_withdrawal` and `prove_for_publication_freshWallet_complete_and_x1_verifies_transfer` / `_withdrawal` (4 theorems): removed 14 binders `hrc : ContractRangeContains`, `hric : ContractRangeInclusiveContains`, `rangeRow : I2.StdRangeInclusiveContains`, `mapId : I2.StdArrayMapIdentityM31`, `contents : I2.StdVecReserveContents`, `asSliceQM31 : I3.StdVecAsSliceQM31Adopted16Nov`, `hopt32 : I1.StdOptionEqU32`, `andT`, `andW`, `asSliceM31 : StdVecAsSliceM31`, `tfRow : StdTryFromVecQM31Row`, `has_slice : StdVecAsSliceRow`, `optEq : StdOptionEqQM31Total`, `hopt_as_ref : OptionAsRefCommitmentRow`; retyped `reserve72 : I2.StdVecReserveRows72Success` to `I2.StdVecTryReserveExactRows72Success`. The call of `honestCall21_no_terminal` passes `guard2.toTryReserveContents` as in CpAlignComposed.
  - `emitted_freshWallet_unconditional_outcome_transfer` / `_withdrawal`: removed `hrc hric rangeRow mapId hopt32 andT andW`; retyped `contents : I2.StdVecReserveContents` to `I2.StdVecTryReserveExactContents`.
  - Conclusions are unchanged in all eight.
- Environment (cpport2d_env_check.py, CPPORT2D-ENV-CHECK.txt): OWN_OBJECTS=2, TRANSITIVE_TOTAL=7754, ProverAspis.* 4 of 4 from the pinrep default root with sha match, 0 stale edges, 0 stale prover-cone objects, VERDICT=SINGLE_ENVIRONMENT_CPPORT2D_OK. Root sealed (2 objects), SHA256SUMS sha256 bce11d5aae5574912f6bdd3959f94f739ed612f4cc39c02aeb343d0701a9d495; 87 GiB free.
- Axioms (8 public declarations; `published_finish_*` are private and not nameable from outside the file): 0 sorryAx / ofReduceBool / trustCompiler; non-standard names: publicChecks_* 10; the four emitted / prove_for_publication theorems 51 to 52; the two unconditional-outcome theorems 51; 52 distinct names in all, all translated Rust library or host functions (AspisX1, core, alloc, Array, BoxArray, Pair, Slice, prover.r1p_verdict_or_reject, aspis_prover.host_hashv, getrandom_1, solana_pubkey, zeroize). Runner ok=False only because of these. CPPORT2D-AXIOMS.json.
- Table: SELECTION-COMPLETENESS-LINK.tsv 124 rows. relmap --check: Failures 0. completeness_rows.py check: 27 of 27. Host-identifier scan: 0 hits. README count 124.

## Fourth step, part B: `CpAlignFinalAdopted.lean` (new module, no existing statement edited)
Root OFFLOADS/codex-pv-cpport2f-20261208/objects (first line of tools/cpport/cpport2f_paths.txt, then cpport2d_paths.txt), sealed, 1 object, SHA256SUMS sha256 ece1f5733630c70b75a13fe801ac0f0495f5737dba31d4712b32faad0d16e224. History: the module was first compiled and sealed in the root cpport2e-20261208 (commit 2a9c3e5adbf, which derived 3 hypotheses); `platform` was then also made derivable, the sealed root could not be reused (the runner refuses a sealed work_dir), so the final module was recompiled in the new root cpport2f; cpport2e is superseded and its records were removed from the tree. A scratch module used to look up names (not part of the tree) was compiled in cpport2e only. Compile 3.73 s, peak 6,490,484 KiB, swap 0 (final); earlier failures: missing `import CpRowsDerivations`, then the `hResPA` derivation below. Environment: SINGLE_ENVIRONMENT_CPPORT2F_OK (OWN_OBJECTS=1, 0 stale, ProverAspis 4 of 4 from pinrep). Axioms (5 declarations, CPPORT2F-AXIOMS.json): 0 sorryAx / ofReduceBool / trustCompiler; non-standard: the lemma 1 (the `AspisX1` `Option::eq` library function itself), the four theorems 51, 51, 52, 52, all translated library or host functions.
1. `contractOptEqU64_of_x1OptionEqU64 : X1OptionEqU64 → AspisRefine.TransitionW11.ContractOptEqU64` COMPILED. Name resolution checked first (`set_option pp.fullNames true`): `ContractOptEqU64` is `∀ x : U64, AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq Aeneas.Std.core.cmp.PartialEqU64 (some x) (some x) = ok true`, the same `AspisX1` constant as in `X1OptionEqU64` (`CpVerif.TerminalBridge`). Proof: instantiate the row at `(some x, some x)` and `simp`.
2. `hAny` is NOT derivable and was NOT replaced. `docs/completeness/COMPLETENESS-ROWS.md` (section hAny) says `Iterator.any.default` of ProverAspis and of AspisX1 are two unrelated axioms, so `hAny : ∀ ce, PA.any.default ... ce () = X1.any.default ... ce ()` is unprovable. `hAnyPA` plus `ContractAny` give, only for chunks-exact iterators, `∃ next, ... = ok (any, next)` on each side with the returned iterator state existential; they do not make the two sides equal, and `hAny` also ranges over iterators not built by `chunks_exact`. CpRowsDerivations derives the `merkle_verdict` equality (`eq_merkle_verdict_of_contracts`), not `hAny`. Dropping `hAny` from the composed theorem needs the CpRows adopted verifier theorems at two call sites (CpAlignStage24Pre line 680, `CpVerif.model_accepted_implies_client_self_verify_ok`; CpAlignStage24 line 342, `CpVerif.verify_unobserved_x1_to_pa`) and re-proved copies of the Stage24 theorems above them: new proofs, not done. In the `_adopted` theorems `hAny` stays exactly as in the original.
3. Four theorems `emitted_freshWallet_complete_and_x1_verifies_{transfer,withdrawal}_adopted` and `prove_for_publication_freshWallet_complete_and_x1_verifies_{transfer,withdrawal}_adopted`: same conclusion and hypotheses as the originals except four removed, each derived by an existing lemma: `ContractOpt` (from `hOptEqX1`, lemma 1), `hClonePA : PARangeClone` (from `hclone : Pin3Con.StdRangeCloneUsizeTotal` by `CpRows.paRangeClone_of_adopted`), `hOptEqPA : PAOptionEqU64` (from `hopt64 : StdOptionEqU64` by `CpRows.paOptionEqU64_of_adopted`), and `platform : I1.PlatformWord64` (unconditional: `platformWord_holds`, `PlatformWord.lean`). Tried and rejected: `hResPA : PATryReserveExactContents` from `contents_exact : PTOP.R2L.StdTryReserveExactContents` (`paTryReserveExactContents_of_adopted` takes `PTOP.R2L.C.StdVecTryReserveExactContents`, a different statement; type mismatch). `hUnwrapPA` and `hMapPA` have no derivation from the list (their adopted sources `StdResultUnwrapOrElseCircle` is narrower; `arrayMapProver` is not in the list). Not removed although proved elsewhere: `intoIter : StdVecIntoIterU16` and `htry_arr : StdTryFromSliceArrayRow` are proved unconditionally by `PTOP.R2L.Rel2.stdVecIntoIterU16_of_aeneas` / `stdTryFromSliceArrayRow_of_aeneas` (`proofs/privacy/real-prover/release/Rel2Defs.lean`, per OWNER-APPROVAL-LIST section 1 item 4), but that module is outside this folder's import closure and was not imported. `hwallet`, `hEnv`, `DigestAgree` and `HostCoreAttemptAgree` are unchanged. Proof is `exact <original> ... (derived arguments)`. Table: 125 rows. README count 125.

# Fourth step, part C: documents

- `docs/completeness/COMPLETENESS-ROWS.md` has a second part, "Part two: The composed completeness theorem", generated by `completeness_rows.py write2` for `emitted_freshWallet_complete_and_x1_verifies_transfer_adopted`. All 74 hypotheses, one class each, binder text quoted with file:line and (for named definitions) the definition text with file:line; 15 of the adopted prover-package rows are compared with the privacy list entry text (all identical after whitespace). Counts: (i) library rows adopted 29 (18 from the privacy list A-3 to A7-12, 6 verifier trust-map rows, `hNePA` and `hOptEqX1` of 7 December, `hPairNe`, `hSort`, `hDedup` of 8 December); (ii) allocation success 12; (iv) source fact outside the translation 1 (`hwallet`, with the exact wording requested); (v) scope and execution premises and data binders 19; NOT ON ANY ADOPTED LIST 13: `mapRow`, `contents_exact`, `intoIter`, `htry_arr`, `hrev`, `hmap`, `guard2`, `hmapQ`, `hRevSpec`, `hAny`, `hResPA`, `hUnwrapPA`, `hMapPA`, each with what was found. (iii) `DigestAgree` is in the conclusion, not a binder. `HostCoreAttemptAgree` has its own paragraph and definition quote: premise of the `prove_for_publication` form only; no theorem proves it and it is on no list.
- `completeness_rows.py check` now also verifies part two (74 hypotheses, 0 mismatches, plus 27 of 27 for part one).
- Three classifications that rest on judgment and are flagged in the document: `htg` and `hres_agree` are put under (v) (callbacks of the payment record and the wallet store; the privacy page builds `traceGuard` by definition); `zRow` is (i) through privacy list A7-9, which quotes `ZeroizingArray32Row` as the row adopted on 7 December; `row32`, `row64`, `hasref32` are (i) through A7-10 to A7-12 (their text is quoted at the instances `wrap32`, `wrap64`).
- README of the folder: count 125 and a paragraph on the composed theorem (status stays REDUCED, not established; the landing lead decides the status word).
