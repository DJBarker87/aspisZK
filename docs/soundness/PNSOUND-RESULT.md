TARGET: pin-next 20261208; Rust 61f7a4126a5; prover build QUICK only; ProverAspis/Funs.lean sha256 7d045d7a5aa35fcf51939de3b154f706b53df2dd864d28d101181fc5052cfbef; ProverAspis/Funs.olean sha256 prefix 624b0516845d1b51; AspisX1/Funs.lean sha256 a29cb39935ac1d924d61aab55d402cee03851bb18dd975d4d6315f836d0bc14a; AspisX1/Funs.olean sha256 prefix 2b07e937b9aba7db; AspisX2/Funs.lean sha256 b4cfd4762703045fa87e7a599f5e67f73cd4bfb34f28f9569c06101c58b79708; AspisX2/Funs.olean sha256 prefix 5dc6a8bd9b81ba95; WrapD/Funs.lean sha256 d192b47c507c3ecab2077d9b8f2d8f37809bdef357e0c8f0df79542e31371fdd; WrapD/Funs.olean sha256 prefix caf4e1be10254be7; claims are about the 32-bit (wasm32) page build

# gm-pnsound (Soundness Lane) — Pin-Next Proof Repair Result

**VERDICT**: PHASE 1 `own_free` GREEN AND SEALED — **1,114 / 1,114** compilable `own_free` soundness modules compiled (`12` dead contract files excluded; `148` proof modules repaired; `0` sorry; `0` new axioms; `VERDICT=PNSOUND_ENVIRONMENT_OK`; `0` swap). Phase 1 `own_blocked` (`1,638` modules) stopped cleanly on `257` cross-lane boundary edges (`18` `shared` targets in `proofs/privacy/one-payment-relayer/`, `13` `privacy-only` targets, `119` `fund-v3` targets). Phase 2 (`redirect-page-function`) awaits `pnsound.PAGE-GO` (read-only repair plan recorded below).

- **Branch / Commit**: `codex/pn-sound-20261208` at `69c78278549` (pushed to `archive:refs/heads/wip/sound/pn-repair`)
- **Toolchain**: `leanprover/lean4:v4.36.0-rc2`
- **Sealed Object Root**: `OFFLOADS/pn-sound-20261208/objects` (`1,114` `.olean` files, `SHA256SUMS` sha256 `73fd1746ae46de0f4bfb10e8500d61a5d97d5276b5265c256e1d18b29444be46`)
- **Filtered Unchanged Root**: `OFFLOADS/pn-sound-20261208/unchanged/objects` (`3,773` Phase 1 unchanged modules verified byte-identical to `origin/main` `61abe449c8f`, `0` depending on any re-emitted package)

## 1. Cone & Build Counts

| Category | Count | Notes |
|---|---:|---|
| Phase 1 unchanged (reused from filtered root) | 3,773 | Byte-identical to `61abe449c8f`; `120` transitively imported by `own_free` |
| Phase 1 `own_free` total | 1,126 | Soundness-owned, no cross-lane re-emitted dependencies |
| Phase 1 `own_free` compiled GREEN | **1,114** | 100% of compilable `own_free` (`148` repaired, `966` compiled unchanged) |
| Phase 1 `own_free` dead contract modules | 12 | `11` `contracts.*` whose opaque externals were eliminated + `1` `TrustedStd_rangeClone` re-export |
| Phase 1 `own_blocked` (stopped on boundary) | 1,638 | Blocked on `257` cross-lane edges (`shared` privacy-owned, `privacy-only`, `fund-v3`) |
| Phase 2 `redirect-page-function` | 78 (2 direct, 76 transitive) | Not compiled; awaiting `pnsound.PAGE-GO` |

Dead contract modules (no longer applicable because their opaque Rust functions were eliminated from `AspisX1`/`AspisX2`):
`contracts.CoreArraySliceOps_sliceArrayNe`, `contracts.CoreArraySliceOps_arrayMap`, `contracts.CoreOptionResultCombinators_unwrapOrElse`, `contracts.TrustedStd_rangeClone`, `TrustedStd_rangeClone` (re-export), `contracts.CoreArraySliceOps_poolSliceArrayNe`, `contracts.CoreOptionResultCombinators_poolDeposit10`, `contracts.CoreOptionResultCombinators_poolIsOkAnd`, `contracts.CoreOptionResultCombinators_poolOptionTry26`, `contracts.CoreOptionResultCombinators_poolOptionU64Eq18`, `contracts.CoreOptionResultCombinators_poolResultOk`, `contracts.CoreOptionResultCombinators_poolThenSomeUsize24`.

## 2. Headline Theorems: Before (`61abe449c8f`) vs After (`69c78278549`)

Every audited `own_free` soundness headline retains a **character-for-character identical conclusion** to `origin/main` (`61abe449c8f`). No hypothesis was added or weakened; only eliminated opaque-library contract hypotheses disappeared.

| Module | Theorem | Conclusion Diff | Hypotheses Removed (Rust Rewrite) | `#print axioms` After (Non-Std) | `sorryAx` |
|---|---|---|---|---:|---|
| `AspisStage2TransportOCALib` | `AspisRefine.Stage2.rust_failure_bound_oca_lib` | Identical | `sliceArrayNe` (MP-1), `arrayMap` (A-1), `unwrapOrElse` (B-5), `rangeClone` (B-4) | 16 | None |
| `AspisStage2TransportOCALib` | `AspisRefine.Stage2.rust_failure_bound_oca_lib_ctx` | Identical | `sliceArrayNe` (MP-1), `arrayMap` (A-1), `unwrapOrElse` (B-5), `rangeClone` (B-4) | 16 | None |
| `AspisStage2TransportOCALib` | `AspisRefine.Stage2.deployed_acceptance_oca_lib` | Identical | `sliceArrayNe` (MP-1), `arrayMap` (A-1), `unwrapOrElse` (B-5), `rangeClone` (B-4) | 19 | None |
| `AspisPaymentTransport` | `AspisRefine.Payment.concrete_acceptance_transport` | Identical | `sliceArrayNe` (MP-1), `arrayMap` (A-1), `unwrapOrElse` (B-5), `rangeClone` (B-4) | 35 | None |
| `AspisRRCostedKS` | `AspisRefine.Stage2.RRKS.rust_KS_at_transported_budget` | Identical | `sliceArrayNe` (MP-1), `arrayMap` (A-1), `unwrapOrElse` (B-5) | 16 | None |
| `AspisBlitzRustConvW15Final` | `AspisBlitzRustConvW15.rust_model_verdict_eq_off_filter2` | Identical | `sliceArrayNe` (MP-1), `arrayMap` (A-1), `unwrapOrElse` (B-5), `rangeClone` (B-4) | 16 | None |
| `AspisBlitzRustCampW3Restricted` | `AspisBlitzRustCampW3.no_verdict_feedback_campaign_bound` | Identical | None | 0 | None |
| `AspisPoolVerifierPredicate` | `AspisRefine.Pool.terminal_verifier_accepts` | Identical | `poolSliceArrayNe` (MP-1) | 20 | None |

Retained verifier library contracts (unchanged): `AspisContracts.CoreIteratorAny.chunksExactU8` (loop rewrite A-8 was dropped from this pin) and `AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact`.

Opaque external axioms removed from `AspisX1/FunsExternal.lean` (10) and no longer present in any audited headline's `#print axioms`:
- `AspisX1.Shared0Slice.Insts.CoreCmpPartialEqArray.eq`, `AspisX1.Slice.Insts.CoreCmpPartialEqArray.ne` (MP-1)
- `AspisX1.core.array.Array.map` (A-1)
- `AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone` (B-4)
- `AspisX1.core.result.Result.unwrap_or_else` (B-5)
- `AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq` (S2-1 / A-19)
- `AspisX1.core.slice.Slice.first`, `AspisX1.core.option.OptionShared0T.copied` (S2-2)
- `AspisX1.core.slice.Slice.starts_with` (S2-3)
- `AspisX1.core.result.Result.Insts.CoreCloneClone.clone` (S2-6)

Opaque external axioms removed from `AspisX2/FunsExternal.lean` (14, including `Shared0Slice.Insts.CoreCmpPartialEqArray.{eq,ne}`, `Slice.Insts.CoreCmpPartialEqArray.ne`, `core.array.Array.{each_ref,map}`, `core.bool.Bool.then_some`, `core.option.Option.{Insts.CoreCmpPartialEqOption.eq,Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,Insts.CoreOpsTry_traitTry.branch,as_ref,unwrap_or_default}`, `core.result.Result.{and_then,is_err,is_ok_and,ok}`).

## 3. Two Re-Derived Numbers

### 3.1 Verifier Hash Reads per Submission (`1111`)
- **Model-level proof locations** (all in `unchanged`, byte-identical to `61abe449c8f`, no proof change needed):
  - `proofs/soundness/verifier-and-pool/AspisR33Protocol.lean:258` (`AspisR33.verifier_budget`): `(eval H (verifierR33 D E stored pub pf)).1.length ≤ 1111`, summing `136` transcript reads (`transcript_budget`) + `975` terminal Merkle-decision reads (`AspisOneTx.decision_budgetS`).
  - `proofs/soundness/verifier-and-pool/AspisR33Experiment.lean:112` (`AspisR33.verifier_length`): `(eval H (Decision.verifier D s (dV_aspisR33 s) pub pf)).1.length ≤ 1111`.
  - `proofs/foundations/core/AspisRec40CallBudgetAspis.lean:29` (`AspisRec40.verifier_budget_aspis`): `(eval H (AspisRec40.Decision.verifier D (AspisOneTx.dV_aspis s) pub pf)).1.length ≤ 1111`.
  - `proofs/foundations/relayer-updates/AspisRowStarts40.lean:238` (`verifierCharge40`): `((List.range 40).map rowCharge40).sum`.
- **Translated-verifier (`AspisX1`) connection compiled GREEN against pin-next**:
  - `proofs/soundness/verifier-and-pool/refine/AspisStage2TransportOCALib.lean:27,44,61` (`rust_failure_bound_oca_lib_ctx`, `rust_failure_bound_oca_lib`, `deployed_acceptance_oca_lib`) — couples the new translated Rust verifier `AspisX1` to `AspisR33.HitMass.verifier` with `kappa (Q + 1111)` and `verifierCharge40` unchanged.
  - `proofs/soundness/verifier-and-pool/refine/AspisRRCostedKS.lean:41` (`rust_KS_at_transported_budget`) — retains `epsilonKS Q` with `kappa (Q + 1111)` and `verifierCharge40`.
  - `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW15Final.lean:124` (`rust_model_verdict_eq_off_filter2`) — proves exact verdict equality between the new translated Rust verifier (`rustVerdict H c`) and `AspisR33.HitMass.verifier` off `callerFilter2`, `Bad`, and `CirclePointsCoincide`.
- **Campaign-level `Q + k * 1111` wrappers** (`AspisBlitzRustEmbFinal.lean:62,410`, `AspisBlitzRustFinal.lean:140,350`, `AspisBlitzRustCleanFinal.lean`): in `own_blocked` (stopped on the `shared` boundary into privacy-owned `proofs/privacy/one-payment-relayer/prepared-round*` modules).
- **Verdict on `1111`**: **Still holds (`136 + 975 = 1111`), cannot be tightened from this pin.** The pin-next verifier Rust changes replaced stdlib helper calls with plain code and did not add or remove any oracle/hash calls.

### 3.2 Page Post-Processing Reads (`1526`, Phase 2 Only)
- **Not compiled** (awaiting `pnsound.PAGE-GO`). Read-only analysis of the 2 direct Phase 2 modules:
  - `proofs/redirect-resistance/page-function/AspisRRPageCore.lean`: references `prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck` (lines 101, 752) and `realModelNonDegenerateCheck` (lines 488, 526, 536, 591, 650, 658, 662, 787, 791). Once `pnsound.PAGE-GO` supplies the privacy lane's sealed root, align `Fpage` and `emittedRetryReplyAndStoreGen` calls with the privacy lane's repaired `FixQuickCheckBridge` / `AspisRREmitCallEq` (dropping/renaming any `NonDegenerateCheck` trait argument if `prove_masked_retrying_from_timed_with_digest` specialized to the single self-check).
  - `proofs/redirect-resistance/page-function/AspisRRPageOut3Call.lean`: references `WrapD.aspis_r1_cost_probe.prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck` (line 142) and `prover.NonDegenerateCheck.Insts.Aspis_r1_cost_probeProverAttemptCheck` (lines 936, 952, 974, 989, 1007, 1112, 1268, 1281), and builds `preparePackedFromView_obic_nonDead_35` (lines 195–224). Once `pnsound.PAGE-GO` arrives, adapt the `WrapD` / `ProverAspis` check argument and re-derive the `1526` post-processing read bound (`pageOutBudget`, `AspisRRPageOut3*`) against the new `WrapD` and `AspisX1`.

## 4. Environment Check & Receipts

- **Environment check** (`tools/pnsound/pnsound_env_check.py`): **`VERDICT=PNSOUND_ENVIRONMENT_OK`**
  - `ProverAspis.Funs`: `624b0516845d1b51` (OK)
  - `AspisX1.Funs`: `2b07e937b9aba7db` (OK)
  - `AspisX2.Funs`: `5dc6a8bd9b81ba95` (OK)
  - `WrapD.Funs`: `caf4e1be10254be7` (OK)
  - `OWN_OBJECTS=1114`, `TRANSITIVE_TOTAL=1252` (`1,114` own + `120` unchanged + `18` base objects)
  - `STALE_CROSS_ROOT_EDGES=0`, `UNCHANGED_DEP_ON_REEMIT=0`, `MULTI_ROOT_MODULES=0`
- **Ledger receipts** (`OFFLOADS/pn-sound-20261208/LEDGER.tsv`):
  - Unique compiled targets (`exit=0`): `1,114`
  - Max wall time: `80.90s` (`AspisGeometryTables.lean`)
  - Max peak RSS: `5,417,700 KiB` (`5.17 GiB`, `AspisHonestFinalPairs.lean`; cgroup cap `MemoryHigh=6G`, `MemoryMax=8G`, `-M7000`)
  - Max swap: `0`
  - Free disk after seal: `67.87 GiB` (floor `66 GiB`)
  - Axioms audit (`_lane_audit`): `wall=1.65s`, `peak_rss=4,573,756 KiB` (`4.36 GiB`), `swap=0`

## 5. Stopped-On Cross-Lane Boundary Edges (`own_blocked` = 1,638 modules)

Per scope rules, no module belonging to `fund-v3`, `privacy-*`, or `shared` outside `proofs/soundness/` was compiled in our root:

### 5.1 Privacy-Owned `shared` Targets (18 targets, 26 edges)
| Target Module (`shared`, under `proofs/privacy/`) | Importing Soundness Modules |
|---|---|
| `AspisRR163Budgets` (`proofs/privacy/one-payment-relayer/prepared-round4/AspisRR163Budgets.lean`) | `AspisRR163Views` |
| `AspisRR163Campaign` (`proofs/privacy/one-payment-relayer/prepared-round4/AspisRR163Campaign.lean`) | `AspisRR163Inventory` |
| `AspisRR163Cuts` (`proofs/privacy/one-payment-relayer/prepared-round7/AspisRR163Cuts.lean`) | `AspisRR163Selected` |
| `AspisRR163End` (`proofs/privacy/one-payment-relayer/prepared-round6/AspisRR163End.lean`) | `AspisRR163Masses`, `AspisRR163Selected` |
| `AspisRR168Budgets` (`proofs/privacy/one-payment-relayer/prepared-round7/AspisRR168Budgets.lean`) | `AspisRR168Views` |
| `AspisRR168Campaign` (`proofs/privacy/one-payment-relayer/prepared-round7/AspisRR168Campaign.lean`) | `AspisRR168Inventory` |
| `AspisRR168End` (`proofs/privacy/one-payment-relayer/prepared-round7-next/AspisRR168End.lean`) | `AspisRR168Masses`, `AspisRR168Satisfier` |
| `AspisRR168Operational` (`proofs/privacy/one-payment-relayer/prepared-round7-final/AspisRR168Operational.lean`) | `AspisRR168Satisfier`, `AspisRR168Transport`, `AspisRR172CampaignReads` |
| `AspisRR171PublicationFinding` (`proofs/privacy/one-payment-relayer/prepared-round8-independent/AspisRR171PublicationFinding.lean`) | `AspisRR171FreshLaw` |
| `AspisRR173Terminal` (`proofs/privacy/one-payment-relayer/prepared-round8-independent/AspisRR173Terminal.lean`) | `AspisRR174Eligible` |
| `AspisRR177Campaign` (`proofs/privacy/one-payment-relayer/prepared-round9/AspisRR177Campaign.lean`) | `AspisRR178Clean` |
| `AspisRR180Terminal` (`proofs/privacy/one-payment-relayer/prepared-round9/AspisRR180Terminal.lean`) | `AspisRR181Budgets`, `AspisRR183Reference`, `AspisRR186End` |
| `AspisRR185Fresh` (`proofs/privacy/one-payment-relayer/prepared-round9/AspisRR185Fresh.lean`) | `AspisRR186Trees` |
| `AspisRR188End` (`proofs/privacy/one-payment-relayer/prepared-round9/AspisRR188End.lean`) | `AspisRR188Instance`, `AspisRR189Outside` |
| `AspisRR190Match` (`proofs/privacy/one-payment-relayer/prepared-round9/AspisRR190Match.lean`) | `AspisRR190End` |
| `AspisRR198Phase` (`proofs/privacy/one-payment-relayer/prepared-round9/AspisRR198Phase.lean`) | `AspisRR198Fresh`, `AspisRR199Collide` |
| `AspisRR205View` (`proofs/privacy/one-payment-relayer/prepared-round9/AspisRR205View.lean`) | `AspisRR205Ref` |
| `AspisRR206Addr` (`proofs/privacy/one-payment-relayer/prepared-round9/AspisRR206Addr.lean`) | `AspisRR206Node` |

### 5.2 `privacy-only` Targets (13 targets, 26 edges)
| Target Module (`privacy-only`) | Importing Soundness Modules |
|---|---|
| `RplB4Defs` (`proofs/redirect-resistance/multi-payment/lean/RplB4Defs.lean`) | `AspisRRSeam3ProviderA`, `AspisRRTableB4Tree`, `AspisRRTableCoreSys` |
| `RplB4Final` (`proofs/redirect-resistance/multi-payment/lean/RplB4Final.lean`) | `AspisRRSeam3ProviderA` |
| `RplB4StaleBound` (`proofs/redirect-resistance/multi-payment/lean/RplB4StaleBound.lean`) | `AspisRRSeam3ProviderA`, `AspisRRTableCoreAdaptive` |
| `RplPremB2aFrames` (`proofs/redirect-resistance/multi-payment/lean/RplPremB2aFrames.lean`) | `AspisRRSeam2Call`, `AspisRRTableB4Row` |
| `RplPremB2aSourceCodec` (`proofs/redirect-resistance/multi-payment/lean/RplPremB2aSourceCodec.lean`) | `AspisRREnvParser` |
| `RplPremBridge` (`proofs/redirect-resistance/multi-payment/lean/RplPremBridge.lean`) | `AspisRRTableAbsCap` |
| `RplPremClassified` (`proofs/redirect-resistance/multi-payment/lean/RplPremClassified.lean`) | `AspisRRSeam2Call`, `AspisRRTableB4Row` |
| `RplPremLabels` (`proofs/redirect-resistance/multi-payment/lean/RplPremLabels.lean`) | `AspisRRSeam2Call`, `AspisRRTableAbsLabels` |
| `RplPremTypes` (`proofs/redirect-resistance/multi-payment/lean/RplPremTypes.lean`) | `AspisRREnvCore` |
| `RplRoot2Inventory` (`proofs/redirect-resistance/multi-payment/lean/RplRoot2Inventory.lean`) | `AspisRRTableRowInv` |
| `RplRootData` (`proofs/redirect-resistance/multi-payment/lean/RplRootData.lean`) | `AspisRRSeam2Call`, `AspisRRTableAbsLabels`, `AspisRRTableB4Row`, `AspisRRTableGlueAdaptive`, `AspisRRTableGlueHit`, `AspisRRTableRowInv`, `AspisRRTableRowRaw` |
| `RplSeparateResample` (`proofs/redirect-resistance/multi-payment/lean/RplSeparateResample.lean`) | `AspisRREnvGuard` |
| `RplSwapBoundFinal` (`proofs/redirect-resistance/multi-payment/lean/RplSwapBoundFinal.lean`) | `AspisRREnvGuard`, `AspisRRTableGlueCarrier` |

### 5.3 `fund-v3` Targets (119 distinct targets, 205 edges)
Owned by the landing lead (`rule == fund-v3`, e.g., `AspisDepositVault16`, `AspisWithdrawSource24`, `AspisWithdrawJointTail21`, `AspisPoolLoggedSimulation28`, `AspisRolloverLink40`, `contracts.RuntimeCpi_children28`, etc.). Full edge list recorded in `tools/pnsound/pnsound_closure.json` (`boundary_edges`).

## 6. Every Repaired Module (148 modules)

All three changed verifier loops from `LOOPS.tsv` were re-proved with unchanged statements:
- `sum_high_loop0` (B-4): `AspisSemanticHighRanges.lean` (`sum_high_on`)
- `validate_transition_loop` (A-19): `BindValidationTransition.lean`, `AspisBlitzRustConvW14Step1.lean`, `AspisBlitzRustConvW15Filter.lean`
- `state_only_poseidon.external_linear_lazy_loop0` (A-1): `AspisSemanticPoseidonGroupLoop.lean`

| Module | File | Repair Kind |
|---|---|---|
| `AspisPoolPayoutCodec` | `proofs/soundness/relayer-updates/refine/AspisPoolPayoutCodec.lean` | kind 3 (opaque-gone contract removed) |
| `AspisPoolReadonlyAcceptance` | `proofs/soundness/relayer-updates/refine/AspisPoolReadonlyAcceptance.lean` | kind 3 (opaque-gone contract removed) |
| `AspisPoolRequestCodec` | `proofs/soundness/relayer-updates/refine/AspisPoolRequestCodec.lean` | kind 2 (dead contract import dropped) |
| `AspisPoolRequestDecode` | `proofs/soundness/relayer-updates/refine/AspisPoolRequestDecode.lean` | kind 3 (opaque-gone contract removed); kind 4 (body changed) |
| `AspisPoolRequestRoundtrip` | `proofs/soundness/relayer-updates/refine/AspisPoolRequestRoundtrip.lean` | kind 3 (opaque-gone contract removed) |
| `AspisPoolTerminalAcceptance` | `proofs/soundness/relayer-updates/refine/AspisPoolTerminalAcceptance.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticCompositionModel` | `proofs/soundness/relayer-updates/refine/AspisSemanticCompositionModel.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticCompositionRows` | `proofs/soundness/relayer-updates/refine/AspisSemanticCompositionRows.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPacked` | `proofs/soundness/relayer-updates/refine/AspisSemanticPacked.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPackedEndpoint` | `proofs/soundness/relayer-updates/refine/AspisSemanticPackedEndpoint.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticValueAccumulate` | `proofs/soundness/relayer-updates/refine/AspisSemanticValueAccumulate.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticValueFactor` | `proofs/soundness/relayer-updates/refine/AspisSemanticValueFactor.lean` | kind 3/4 (downstream adaptation) |
| `AspisBlitzRustConvSourceBoundary` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvSourceBoundary.lean` | kind 3 (opaque-gone contract removed) |
| `AspisBlitzRustConvW12Finish` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW12Finish.lean` | kind 3 (opaque-gone contract removed); kind 4 (body changed) |
| `AspisBlitzRustConvW12Verdict` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW12Verdict.lean` | kind 3 (opaque-gone contract removed); kind 4 (body changed) |
| `AspisBlitzRustConvW13Terminal` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW13Terminal.lean` | kind 3 (opaque-gone contract removed); kind 4 (body changed) |
| `AspisBlitzRustConvW14Step1` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW14Step1.lean` | kind 4 (body changed) |
| `AspisBlitzRustConvW14Step2` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW14Step2.lean` | kind 3 (opaque-gone contract removed) |
| `AspisBlitzRustConvW15Filter` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW15Filter.lean` | kind 3 (opaque-gone contract removed); kind 4 (body changed) |
| `AspisBlitzRustConvW15Final` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW15Final.lean` | kind 3 (opaque-gone contract removed); kind 4 (body changed) |
| `AspisBlitzRustConvW15Semantic` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW15Semantic.lean` | kind 3 (opaque-gone contract removed); kind 4 (body changed) |
| `AspisBlitzRustConvW4Queries` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW4Queries.lean` | kind 3 (opaque-gone contract removed) |
| `AspisBlitzRustConvW4Semantic` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW4Semantic.lean` | kind 3 (opaque-gone contract removed) |
| `AspisBlitzRustConvW5Caller` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW5Caller.lean` | kind 3 (opaque-gone contract removed) |
| `AspisBlitzRustConvW6ModelUnpack` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW6ModelUnpack.lean` | kind 3 (opaque-gone contract removed) |
| `AspisBlitzRustConvW6Prepared` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW6Prepared.lean` | kind 3 (opaque-gone contract removed) |
| `AspisBlitzRustConvW6Tail` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW6Tail.lean` | kind 3 (opaque-gone contract removed) |
| `AspisBlitzRustConvW9Emit` | `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW9Emit.lean` | kind 3 (opaque-gone contract removed); kind 4 (body changed) |
| `AspisAcceptanceJoin` | `proofs/soundness/verifier-and-pool/refine/AspisAcceptanceJoin.lean` | kind 3 (opaque-gone contract removed) |
| `AspisAcceptanceJoinOC` | `proofs/soundness/verifier-and-pool/refine/AspisAcceptanceJoinOC.lean` | kind 3 (opaque-gone contract removed) |
| `AspisAcceptanceJoinOCA` | `proofs/soundness/verifier-and-pool/refine/AspisAcceptanceJoinOCA.lean` | kind 3 (opaque-gone contract removed) |
| `AspisAcceptanceParserCut` | `proofs/soundness/verifier-and-pool/refine/AspisAcceptanceParserCut.lean` | kind 3 (opaque-gone contract removed) |
| `AspisAdapterEmit` | `proofs/soundness/verifier-and-pool/refine/AspisAdapterEmit.lean` | kind 4 (body changed) |
| `AspisAdapterEntry` | `proofs/soundness/verifier-and-pool/refine/AspisAdapterEntry.lean` | kind 3/4 (downstream adaptation) |
| `AspisAdapterReturn` | `proofs/soundness/verifier-and-pool/refine/AspisAdapterReturn.lean` | kind 3/4 (downstream adaptation) |
| `AspisAdapterStatement` | `proofs/soundness/verifier-and-pool/refine/AspisAdapterStatement.lean` | kind 3/4 (downstream adaptation) |
| `AspisAdapterValidate` | `proofs/soundness/verifier-and-pool/refine/AspisAdapterValidate.lean` | kind 3/4 (downstream adaptation) |
| `AspisCodecParserComposition` | `proofs/soundness/verifier-and-pool/refine/AspisCodecParserComposition.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigCircleSampler` | `proofs/soundness/verifier-and-pool/refine/AspisDigCircleSampler.lean` | kind 3 (opaque-gone contract removed); kind 2 (dead contract import dropped) |
| `AspisDigCircleSemantic` | `proofs/soundness/verifier-and-pool/refine/AspisDigCircleSemantic.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigCircleValues` | `proofs/soundness/verifier-and-pool/refine/AspisDigCircleValues.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigContextQueries` | `proofs/soundness/verifier-and-pool/refine/AspisDigContextQueries.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigFactReaders` | `proofs/soundness/verifier-and-pool/refine/AspisDigFactReaders.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigHmerkle` | `proofs/soundness/verifier-and-pool/refine/AspisDigHmerkle.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigHweights` | `proofs/soundness/verifier-and-pool/refine/AspisDigHweights.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigMsgsParser` | `proofs/soundness/verifier-and-pool/refine/AspisDigMsgsParser.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigMsgsRelation` | `proofs/soundness/verifier-and-pool/refine/AspisDigMsgsRelation.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigPackedSemanticState` | `proofs/soundness/verifier-and-pool/refine/AspisDigPackedSemanticState.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigPackedSuppliers` | `proofs/soundness/verifier-and-pool/refine/AspisDigPackedSuppliers.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigPackedValues` | `proofs/soundness/verifier-and-pool/refine/AspisDigPackedValues.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigPreparedAlignment` | `proofs/soundness/verifier-and-pool/refine/AspisDigPreparedAlignment.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigPreparedCausalState` | `proofs/soundness/verifier-and-pool/refine/AspisDigPreparedCausalState.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigPreparedGammaValues` | `proofs/soundness/verifier-and-pool/refine/AspisDigPreparedGammaValues.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigPreparedModelTail` | `proofs/soundness/verifier-and-pool/refine/AspisDigPreparedModelTail.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigPreparedReaders` | `proofs/soundness/verifier-and-pool/refine/AspisDigPreparedReaders.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigPreparedScalarValues` | `proofs/soundness/verifier-and-pool/refine/AspisDigPreparedScalarValues.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigQueriesModel` | `proofs/soundness/verifier-and-pool/refine/AspisDigQueriesModel.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigQueryCandidates` | `proofs/soundness/verifier-and-pool/refine/AspisDigQueryCandidates.lean` | kind 2 (dead contract import dropped) |
| `AspisDigQueryPairs` | `proofs/soundness/verifier-and-pool/refine/AspisDigQueryPairs.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigRelationModelValues` | `proofs/soundness/verifier-and-pool/refine/AspisDigRelationModelValues.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigSemanticFinishValues` | `proofs/soundness/verifier-and-pool/refine/AspisDigSemanticFinishValues.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigSourceAlignment` | `proofs/soundness/verifier-and-pool/refine/AspisDigSourceAlignment.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigSourceRelation` | `proofs/soundness/verifier-and-pool/refine/AspisDigSourceRelation.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigSourceRho` | `proofs/soundness/verifier-and-pool/refine/AspisDigSourceRho.lean` | kind 3 (opaque-gone contract removed) |
| `AspisDigVerifiedValues` | `proofs/soundness/verifier-and-pool/refine/AspisDigVerifiedValues.lean` | kind 3 (opaque-gone contract removed) |
| `AspisFinalHfinal` | `proofs/soundness/verifier-and-pool/refine/AspisFinalHfinal.lean` | kind 3 (opaque-gone contract removed) |
| `AspisFirstFoldEndpointOCA` | `proofs/soundness/verifier-and-pool/refine/AspisFirstFoldEndpointOCA.lean` | kind 3 (opaque-gone contract removed) |
| `AspisFirstGammaContext` | `proofs/soundness/verifier-and-pool/refine/AspisFirstGammaContext.lean` | kind 3 (opaque-gone contract removed) |
| `AspisGeomHsecondOCAProved` | `proofs/soundness/verifier-and-pool/refine/AspisGeomHsecondOCAProved.lean` | kind 3 (opaque-gone contract removed) |
| `AspisGeomHweightsProved` | `proofs/soundness/verifier-and-pool/refine/AspisGeomHweightsProved.lean` | kind 3 (opaque-gone contract removed) |
| `AspisGeomSavedState` | `proofs/soundness/verifier-and-pool/refine/AspisGeomSavedState.lean` | kind 3 (opaque-gone contract removed) |
| `AspisMerkleEndpointDomain` | `proofs/soundness/verifier-and-pool/refine/AspisMerkleEndpointDomain.lean` | kind 3 (opaque-gone contract removed) |
| `AspisMerkleHmerkle` | `proofs/soundness/verifier-and-pool/refine/AspisMerkleHmerkle.lean` | kind 3 (opaque-gone contract removed) |
| `AspisMerkleModelRoots` | `proofs/soundness/verifier-and-pool/refine/AspisMerkleModelRoots.lean` | kind 3 (opaque-gone contract removed) |
| `AspisMerklePreparedQueries` | `proofs/soundness/verifier-and-pool/refine/AspisMerklePreparedQueries.lean` | kind 3 (opaque-gone contract removed) |
| `AspisParserAdmission` | `proofs/soundness/verifier-and-pool/refine/AspisParserAdmission.lean` | kind 3 (opaque-gone contract removed) |
| `AspisParserAllocatedCut` | `proofs/soundness/verifier-and-pool/refine/AspisParserAllocatedCut.lean` | kind 3 (opaque-gone contract removed) |
| `AspisParserBufferedPath` | `proofs/soundness/verifier-and-pool/refine/AspisParserBufferedPath.lean` | kind 3 (opaque-gone contract removed) |
| `AspisParserCanonicalJoin` | `proofs/soundness/verifier-and-pool/refine/AspisParserCanonicalJoin.lean` | kind 3 (opaque-gone contract removed) |
| `AspisParserHeader` | `proofs/soundness/verifier-and-pool/refine/AspisParserHeader.lean` | kind 3 (opaque-gone contract removed); kind 2 (dead contract import dropped); kind 4 (body changed) |
| `AspisParserPackedPath` | `proofs/soundness/verifier-and-pool/refine/AspisParserPackedPath.lean` | kind 3 (opaque-gone contract removed) |
| `AspisParserPackedResults` | `proofs/soundness/verifier-and-pool/refine/AspisParserPackedResults.lean` | kind 3 (opaque-gone contract removed) |
| `AspisParserPrepareComposition` | `proofs/soundness/verifier-and-pool/refine/AspisParserPrepareComposition.lean` | kind 3 (opaque-gone contract removed) |
| `AspisParserSummed` | `proofs/soundness/verifier-and-pool/refine/AspisParserSummed.lean` | kind 3 (opaque-gone contract removed) |
| `AspisPaymentCodecTransport` | `proofs/soundness/verifier-and-pool/refine/AspisPaymentCodecTransport.lean` | kind 2 (dead contract import dropped) |
| `AspisPaymentResultAgreement` | `proofs/soundness/verifier-and-pool/refine/AspisPaymentResultAgreement.lean` | kind 3 (opaque-gone contract removed); kind 2 (dead contract import dropped); kind 4 (body changed) |
| `AspisPaymentSnapshot` | `proofs/soundness/verifier-and-pool/refine/AspisPaymentSnapshot.lean` | kind 3/4 (downstream adaptation) |
| `AspisPaymentTransport` | `proofs/soundness/verifier-and-pool/refine/AspisPaymentTransport.lean` | kind 3 (opaque-gone contract removed) |
| `AspisPoolVerifierPredicate` | `proofs/soundness/verifier-and-pool/refine/AspisPoolVerifierPredicate.lean` | kind 3 (opaque-gone contract removed) |
| `AspisRRCostedKS` | `proofs/soundness/verifier-and-pool/refine/AspisRRCostedKS.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSecondHsecondOC` | `proofs/soundness/verifier-and-pool/refine/AspisSecondHsecondOC.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSecondOffCollision` | `proofs/soundness/verifier-and-pool/refine/AspisSecondOffCollision.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemBAppend` | `proofs/soundness/verifier-and-pool/refine/AspisSemBAppend.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemBAppendLevel` | `proofs/soundness/verifier-and-pool/refine/AspisSemBAppendLevel.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemBAppendSum` | `proofs/soundness/verifier-and-pool/refine/AspisSemBAppendSum.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemBEmptyRoot` | `proofs/soundness/verifier-and-pool/refine/AspisSemBEmptyRoot.lean` | kind 3 (opaque-gone contract removed); kind 2 (dead contract import dropped) |
| `AspisSemBEvaluate` | `proofs/soundness/verifier-and-pool/refine/AspisSemBEvaluate.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemBEvaluateNative` | `proofs/soundness/verifier-and-pool/refine/AspisSemBEvaluateNative.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemBInterfaces` | `proofs/soundness/verifier-and-pool/refine/AspisSemBInterfaces.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemBPatterns` | `proofs/soundness/verifier-and-pool/refine/AspisSemBPatterns.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemBPrepare8` | `proofs/soundness/verifier-and-pool/refine/AspisSemBPrepare8.lean` | kind 3 (opaque-gone contract removed); kind 2 (dead contract import dropped); kind 4 (body changed) |
| `AspisSemBPublicDigest` | `proofs/soundness/verifier-and-pool/refine/AspisSemBPublicDigest.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemBPublicNative` | `proofs/soundness/verifier-and-pool/refine/AspisSemBPublicNative.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticDigestFact` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticDigestFact.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticFinishMasked` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticFinishMasked.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticHighRanges` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticHighRanges.lean` | kind 3 (opaque-gone contract removed); kind 4 (body changed) |
| `AspisSemanticHsem` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticHsem.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticHsemDigest` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticHsemDigest.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticInitialModel` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticInitialModel.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPackedBegin` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPackedBegin.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPathAccumulate` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPathAccumulate.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPoseidonExternal` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonExternal.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPoseidonFullPair` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonFullPair.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPoseidonFullRound` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonFullRound.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPoseidonGroupLoop` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonGroupLoop.lean` | kind 3 (opaque-gone contract removed); kind 4 (body changed) |
| `AspisSemanticPoseidonGroupStep` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonGroupStep.lean` | kind 3 (opaque-gone contract removed); kind 4 (body changed) |
| `AspisSemanticPoseidonGroups` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonGroups.lean` | kind 3 (opaque-gone contract removed); kind 2 (dead contract import dropped) |
| `AspisSemanticPoseidonInternalConstants` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonInternalConstants.lean` | kind 3/4 (downstream adaptation) |
| `AspisSemanticPoseidonInternalMaps` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonInternalMaps.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPoseidonInternalPair` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonInternalPair.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPoseidonLeading` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonLeading.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPoseidonLocalPacked` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonLocalPacked.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPoseidonM31Round` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonM31Round.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPoseidonMap4` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonMap4.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPoseidonOracle` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonOracle.lean` | kind 3 (opaque-gone contract removed); kind 4 (body changed) |
| `AspisSemanticPoseidonPackedExternal` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonPackedExternal.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPoseidonPackedGroups` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonPackedGroups.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPoseidonPackedRound` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonPackedRound.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticPoseidonSelector` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticPoseidonSelector.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticScheduleAccumulate` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticScheduleAccumulate.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticScheduleSetup` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticScheduleSetup.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticSourceClaims` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticSourceClaims.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticSourceEquation` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticSourceEquation.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticSourceFinish` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticSourceFinish.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticSourceTerminal` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticSourceTerminal.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticTerminalExact` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticTerminalExact.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticTerminalModel` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticTerminalModel.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticTerminalRows` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticTerminalRows.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticTerminalWide` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticTerminalWide.lean` | kind 3 (opaque-gone contract removed) |
| `AspisSemanticValueSelectors` | `proofs/soundness/verifier-and-pool/refine/AspisSemanticValueSelectors.lean` | kind 3 (opaque-gone contract removed) |
| `AspisStage2Entry` | `proofs/soundness/verifier-and-pool/refine/AspisStage2Entry.lean` | kind 4 (body changed) |
| `AspisStage2ObservationLaw` | `proofs/soundness/verifier-and-pool/refine/AspisStage2ObservationLaw.lean` | kind 3/4 (downstream adaptation) |
| `AspisStage2TransportOC` | `proofs/soundness/verifier-and-pool/refine/AspisStage2TransportOC.lean` | kind 3 (opaque-gone contract removed) |
| `AspisStage2TransportOCA` | `proofs/soundness/verifier-and-pool/refine/AspisStage2TransportOCA.lean` | kind 3 (opaque-gone contract removed) |
| `AspisStage2TransportOCALib` | `proofs/soundness/verifier-and-pool/refine/AspisStage2TransportOCALib.lean` | kind 3 (opaque-gone contract removed) |
| `AspisStage2TransportOCASeven` | `proofs/soundness/verifier-and-pool/refine/AspisStage2TransportOCASeven.lean` | kind 3 (opaque-gone contract removed) |
| `AspisStage2TransportOCASix` | `proofs/soundness/verifier-and-pool/refine/AspisStage2TransportOCASix.lean` | kind 3 (opaque-gone contract removed) |
| `BindValidationTransition` | `proofs/soundness/verifier-and-pool/refine/bind/BindValidationTransition.lean` | kind 4 (body changed) |

## 7. What Was Not Done

- `own_blocked` (`1,638` modules, including `AspisBlitzRustFinal`, `AspisBlitzRustCleanFinal`, `AspisBlitzRustEmbFinal`, `AspisBlitzRustAllocFinal`, and `fund-v3`-dependent pool/deposit/withdraw modules): stopped cleanly at the `257` cross-lane boundary edges; ready to resume as soon as the privacy lane's and `fund-v3`'s sealed roots are added to `paths.txt`.
- Phase 2 (`redirect-page-function`, `2` direct + `76` transitive modules, plus re-derivation of `1526`): not compiled because `pnsound.PAGE-GO` has not yet been created by the lead.
