PRIVACY LANE GREEN (18/18 quick privacy headlines green; 3,786/3,786 non-dropped priv green; 39/39 soundness handover targets green and sealed; 3,735/3,735 non-dropped comp green [4/4 completeness-link headlines green]; 4,483/4,488 combined cone built; 0 in-scope failures; 5 dropped contract modules unimported; 0 blocked; 312 .lean files repaired; 0 weakened conclusions; 0 sorryAx/Lean.ofReduceBool/Lean.trustCompiler; quick privacy headline axioms 40 -> 27; completeness-link headline non-std axioms 51 -> 32; env VERDICT=PINNEXT_ENVIRONMENT_OK on all 8 manifests; full root and for-sound snapshot sealed).

TARGET: pin-next 20261208; Rust 61f7a4126a5; prover build QUICK only; ProverAspis/Funs.lean sha256 7d045d7a5aa35fcf51939de3b154f706b53df2dd864d28d101181fc5052cfbef; ProverAspis/Funs.olean sha256 prefix 624b0516845d1b51; AspisX1/Funs.olean prefix 2b07e937b9aba7db; AspisX2/Funs.olean prefix 5dc6a8bd9b81ba95; WrapD/Funs.olean prefix caf4e1be10254be7; claims are about the 32-bit (wasm32) page build.

# Pin-Next Proof Repair Report — Privacy Lane (`gm-pnrep`)

## 1. Cone Size and Compilation Summary

- **Integration base**: `eb92caddc2a` (`codex/pn-privacy-20261208`); **final code commit**: `6434c76c925` (pushed to `archive:wip/privacy/pn-repair`; never pushed to `origin`).
- **Filtered unchanged lower root**: `OFFLOADS/pn-privacy-20261208/unchanged/objects` (`4,566` `.olean` objects hard-linked from `OFFLOADS/release-replay-09914f3f685/single/objects`, every module verified to have no emission package in its import closure and byte-identical source to `origin/main`).
- **Joint-root imports**: `1,110` out-of-scope / completeness modules hard-linked from sealed `OFFLOADS/pn-joint-20261208/objects` (`SHA256SUMS` sha256 verified `9b97d2343216939c0db9ec143fc2cf961476da4aa46b5802c06993b43e85535d`; `541` new, `362` byte-identical, `207` replaced with joint copy and all `29` downstream dependents recompiled; `0` overlap with `unchanged/objects`).
- **Combined emission-dependent build cone**: `4,488` modules total (`4,452` built + `5` dropped contract modules no longer imported + `31` blocked by `1` out-of-scope `sound-only` stop):
  - **`hl` subset (18 quick privacy headlines)**: **`2,116 / 2,116`** non-dropped modules **GREEN** (`1` dropped contract `contracts.CoreArraySliceOps_sliceArrayNe` no longer imported).
  - **`priv` subset (full privacy lane + 25 shared relayer modules)**: **`3,786 / 3,786`** non-dropped modules **GREEN** (`3` dropped contract modules no longer imported; **0** failures, **0** blocked).
  - **Soundness handover (`for-sound`)**: **39 / 39** privacy targets blocking `gm-pnjoint` (`PNJOINT-RESULT.md` Section 9, `d76e22a9722`) **GREEN** and sealed in `OFFLOADS/pn-privacy-20261208/for-sound/objects` (`2,244` objects, `SHA256SUMS` sha256 `f9df5ee06fc12876be671e751a86bb616b016b2406f5ccd2b07bf4ad68abc73f`, `0` duplicates vs `pn-joint`, `pn-sound`, `pn-custody`, `unchanged`).
  - **`comp` subset (`completeness-link` + emission-dependent `completeness`)**: **`3,704 / 3,704`** unblocked modules **GREEN** (`0` in-scope failures; `5` dropped contract modules unimported; `31` modules blocked solely by out-of-scope `sound-only` `AspisBlitzRustConvW5Campaign`).

## 2. Repaired Modules (`297` `.lean` Files) and Repair Kinds

All `297` edited `.lean` files fall strictly into the authorized repair kinds (no weakened conclusions, no added hypotheses, no new library rows, no model-definition changes, no `sorry`, no `native_decide`, no new axioms, no new file-wide `maxHeartbeats`/`maxRecDepth`):

| Area | Count | Repair kinds & summary |
| --- | ---: | --- |
| `proofs/prover-rust/trace-and-checks` | 62 | Kind 3/4: dropped eliminated `Array.map`, `Range.clone`, `Pair.eq`, `core.mem.take` rows; adapted `sum_high_loop0.body` (LOOPS #1), `external_linear_lazy_loop0.body` (LOOPS #3), `add_value_lanes`, `empty_root`, `from_fn`, `core.mem.replace`. |
| `proofs/completeness/real-prover-link` | 42 | Kind 2/3/4: dropped eliminated `Array.map`/`Range.clone`/`Option::eq`/`Result::unwrap_or_else`/`Pair.ne`/`Pair.eq`/`SliceArrayNe` rows; adapted `known_node_loop.body` (LOOPS #4), `validate_transition_loop`, `empty_root`, `add_value_lanes`, `external_linear_*`, `interpolated_internal_pair`, `evaluate_state_only_poseidon_oracle_projected`, `query_words`, `parse_shape`, `children` cast; restated `CoreCheck -> NonDegenerateCheck` in `CpLinkRefusalEmitted`. |
| `proofs/privacy/real-prover` | 31 | Kind 1/2/3/4: `R1PublicChallenges` rename (`R2LAsm3Quick`, `FixQuickCheckBridge`, `R2LJoinNonDegCheckBridge`); `CoreCheck -> NonDegenerateCheck` (`R2LAsm*`, `R2LAsm2*`, `R2LAsm3PerCall`); Kind 3 removal of dropped library rows across `R2LFinal*`, `Fix*`, `PvFinalTheorem`, `WrapDRel`, `Rel2RelBrowser`, `Rel2RelRust`, `Rel2Exhibit`, `RSupQCoin*`. |
| `proofs/completeness/model` | 28 | Kind 3/4: all 28 `AspisHonest*.lean` modules updated to drop eliminated `ContractMap`, `ContractClone`, `ContractOptEqU64` rows and adapt `AspisHonestTransitionW11` to the new `validate_transition_loop` taking `after`. |
| `proofs/prover-rust/attempt-glue` | 22 | Kind 2/3/4: dropped `Pair.eq`, `Option::branch`, `core.mem.take`, `Array.map`, `Range.clone`, `Option<u64>::eq`, `Result::unwrap_or_else`; restated `CoreCheck -> NonDegenerateCheck`. |
| `proofs/prover-rust/attempt-core` | 21 | Kind 3/4: dropped `Pair.eq`, `Option::branch`, `core.mem.take`, `Array.map`, `Range.clone`, `Option<u64>::eq`, `Result::unwrap_or_else`; adapted `AppendChildren12` to direct `Usize -> U32` cast. |
| `proofs/privacy/one-payment-relayer` | 20 | Kind 1/2/3/4: `R1PublicChallenges` rename (`R2LRepairStage8`, `R2LExitsPostOracle`); `CoreCheck -> NonDegenerateCheck` (`R2LSingleAttemptInterface`, `R2LRepair*`); Kind 3 removal of dropped contracts (`AspisPublicationPackedParser`, `R2LRepair*`, `Pin3Con*`, `Pin3Redo*`). |
| `proofs/prover-rust/folded-sumcheck` | 18 | Kind 3/4: dropped `Array.map`, `Pair.eq`, `core.mem.take`, `Result::unwrap_or_else`; adapted `R2LS7*` / `I3*S7` / `PartialCellLawsS7` to plain code. |
| `proofs/privacy/many-payments` | 15 | Namespace clash rename (`WireMultiStartPrivacy`, `WireMultiPrefixPrivacy`: `ManySpend.MultiStartPrivacy.privacy_starts` -> `ManySpend.WireMultiStartPrivacy.privacy_starts`, 0 users outside scope); Kind 2/3 (`R2LInterfaces`, `R2LInhab*`, `MfFixNonzeroFee`, `W32iStdRowsNoPlatform`). |
| `proofs/prover-rust/attempt-bridge` | 9 | Kind 3: dropped `Pair.eq`, `Array.map`, `Option::branch`, `core.mem.take`. |
| `proofs/prover-rust/attempt-effects` | 7 | Kind 3: dropped `Option::branch`, `core.mem.take`, `Result::unwrap_or_else`. |
| `proofs/prover-rust/stage-8-prelude` | 6 | Kind 2/3: `CoreCheck -> NonDegenerateCheck` (`R2LX8ActivePoleBridge`); dropped `Pair.eq`, `Array.map`, `Range.clone`, `Option<u64>::eq`. |
| `proofs/prover-rust/stage-8-opening` | 5 | Kind 2/3: deleted unused `prove_from_semantics_outcome_eq_coreCheck` (`R2LS8Outcome`); dropped eliminated library rows (`R2LS8*`). |
| `proofs/prover-rust/stage-7-sumcheck` | 3 | Kind 3/4: dropped `Array.map`, `core.mem.take`, `Result::unwrap_or_else`. |
| `proofs/prover-rust/stage-5-7` | 3 | Kind 3: dropped `Array.map`, `core.mem.take`, `Range.clone`. |
| `proofs/prover-rust/writers` | 2 | Kind 2 (`Operations`: removed unused `constructor_canonical`); Kind 4 (`WriterInputs`: adapted `children` lift binds). |
| `proofs/prover-rust/quick-restatements` | 1 | Kind 3: `QuickPin3RecordBridge`. |
| `proofs/prover-rust/quick-check-tables` | 1 | Kind 3: `Fix32RowDerivations`. |
| `proofs/prover-rust/merkle-and-storage` | 1 | Kind 3/4: `CompilerRowClient28d`. |

### Statement Changes Summary

- **Namespace clash fix**: `ManySpend.MultiStartPrivacy.privacy_starts` in `proofs/privacy/many-payments/lean-mfcarry/WireMultiStartPrivacy.lean` renamed to `ManySpend.WireMultiStartPrivacy.privacy_starts`; updated `WireMultiPrefixPrivacy.lean`; **0 users outside scope**.
- **Kind 1 (name moved)**: `aspis_z4b_probe.r1_public_challenges.R1PublicChallenges` -> `aspis_prover.R1PublicChallenges` in `R2LJoinNonDegCheckBridge`, `R2LAsm3Quick`, `FixQuickCheckBridge`, `R2LRepairStage8`, `R2LExitsPostOracle`.
- **Kind 2 (removed default-check / constructor declarations)**:
  - Deleted unused `Operations.constructor_canonical` (referenced removed `aspis_core.field.M31.constructor`).
  - Deleted unused `Pin3ConFieldTotal.m31_constructor_total`.
  - Deleted unused `R2LS8Outcome.prove_from_semantics_outcome_eq_coreCheck` (referenced removed `prover.CoreCheck`).
  - Restated surviving theorems/interfaces over `prover.NonDegenerateCheck` instead of removed `prover.CoreCheck` (`R2LAsmStatement`, `R2LAsmRetry`, `R2LAsmFinal`, `R2LAsm2CampaignStep`, `R2LAsm2Campaign`, `R2LAsm3PerCall`, `CompilerRowClient28d`, `R2LInterfaces`, `R2LSingleAttemptInterface`, `R2LGlueReadLists`, `R2LX8ActivePoleBridge`, `R2LGlueStage12Bridge`, `R2LGlueEmittedExistence`, `CpLinkRefusalEmitted`).
- **Kind 3 (eliminated opaque library-row hypotheses removed)**:
  - `harrayMap` (`core.array.Array.map` rewritten as `core.array.from_fn` / plain loops),
  - `hpair` (`Pair.Insts.CoreCmpPartialEqPair.{eq,ne}` rewritten as fieldwise comparison),
  - `optBranch` (`Option::try_branch` / `?` rewritten as explicit `match`),
  - `mt1`, `mt2`, `mt3` (`core.mem.take` rewritten as pure `core.mem.replace`),
  - `hclone` (`Range<usize>::clone` eliminated by explicit index loops),
  - `hopt64` (`Option<u64>::eq` rewritten as explicit `match`),
  - `hunwrap` (`Result::unwrap_or_else` rewritten as explicit `match`),
  - `hSliceNe*` / `StdByteSliceArrayNe` (`Slice.Insts.CoreCmpPartialEqArray.{eq,ne}` replaced by slice-vs-slice comparison).
- **No conclusion was weakened or altered** in any theorem.

## 3. Headline Verification Table (18 Quick Privacy Headlines + 4 Completeness-Link Headlines)

### 3a. Quick Privacy Headlines (`18 / 18` GREEN; `docs/privacy/PNREP-AXIOMS-quick.json`)

- **Statement diff vs `origin/main`**: Final proposition is **character-identical** in all **18 / 18** theorems (`WrapDCore` and `Rel2NonceFile` have 0 diff lines).
- **Axiom audit** (`lane_run.py audit`, rev 7; `exit=0`, `wall=2.31s`, `peak_rss=5,572,304 KiB`, `swap=0`, revision `6434c76c925`):
  - **0** `sorryAx`, **0** `Lean.ofReduceBool`, **0** `Lean.trustCompiler` across all 18 headlines.
  - **0** new non-standard axioms added.
  - **Total distinct non-standard axioms**: **`40 -> 27`** (**13 removed**).

| Module | Headline theorem | Final prop vs `origin/main` | Disappeared hypotheses (Kind 3) | Non-std axioms before -> after |
| --- | --- | --- | --- | ---: |
| `WrapDCore` | `PTOP.R2L.WrapDCore.thin_hostSha256_caller_eq` | identical (0 diff) | none | `34 -> 22` (-12) |
| `WrapDCore` | `PTOP.R2L.WrapDCore.wrapD_eq_clientQuick_retry_then_post` | identical (0 diff) | none | `32 -> 20` (-12) |
| `WrapDRel` | `PTOP.R2L.WrapD.emittedWrapDCampaignObs_eq_rust_page_release` | identical | none | `32 -> 20` (-12) |
| `Rel2NonceFile` | `PTOP.R2L.Rel2.pageNonceFileStore_contractLive` | identical (0 diff) | none | `0 -> 0` (0) |
| `Rel2RelBrowser` | `PTOP.R2L.Rel2.privacy_browser_page_release` | identical | 9 (`harrayMap`, `hpair`, `optBranch`, `mt1`, `mt2`, `mt3`, `hclone`, `hopt64`, `hunwrap`) | `38 -> 25` (-13) |
| `Rel2RelBrowser` | `PTOP.R2L.Rel2.privacy_browser_page_release_rounded` | identical | same 9 | `38 -> 25` (-13) |
| `Rel2RelBrowser` | `PTOP.R2L.Rel2.privacy_browser_page_release_q100_n1` | identical | same 9 | `38 -> 25` (-13) |
| `Rel2RelBrowser` | `PTOP.R2L.Rel2.privacy_browser_page_release_q100_n20` | identical | same 9 | `38 -> 25` (-13) |
| `Rel2RelBrowser` | `PTOP.R2L.Rel2.privacy_browser_page_release_nonceFile` | identical | same 9 | `38 -> 25` (-13) |
| `Rel2RelBrowser` | `PTOP.R2L.Rel2.privacy_browser_page_release_inMemoryStore` | identical | same 9 | `38 -> 25` (-13) |
| `Rel2Exhibit` | `PTOP.R2L.Rel2.rel2Exhibit_regimes_reached_by_allowed_campaign` | identical | none | `0 -> 0` (0) |
| `Rel2Exhibit` | `PTOP.R2L.Rel2.privacy_two_exhibited_payments_browser_page_release` | identical | 8 direct (`harrayMap`, `hpair`, `mt1`, `mt2`, `mt3`, `hclone`, `hopt64`, `hunwrap`; `optBranch` & `arrayMap` also removed from `StdRows3`) | `38 -> 25` (-13) |
| `Rel2RelRust` | `PTOP.R2L.Rel2.privacy_rust_page_release` | identical | same 9 | `38 -> 25` (-13) |
| `Rel2RelRust` | `PTOP.R2L.Rel2.privacy_rust_page_release_rounded` | identical | same 9 | `38 -> 25` (-13) |
| `Rel2RelRust` | `PTOP.R2L.Rel2.privacy_rust_page_release_q100_n1` | identical | same 9 | `38 -> 25` (-13) |
| `Rel2RelRust` | `PTOP.R2L.Rel2.privacy_rust_page_release_q100_n20` | identical | same 9 | `38 -> 25` (-13) |
| `Rel2RelRust` | `PTOP.R2L.Rel2.privacy_rust_page_release_nonceFile` | identical | same 9 | `38 -> 25` (-13) |
| `Rel2RelRust` | `PTOP.R2L.Rel2.privacy_rust_page_release_inMemoryStore` | identical | same 9 | `38 -> 25` (-13) |

**13 non-standard axioms eliminated across the 18 quick privacy headlines**:
1. `Pair.Insts.CoreCmpPartialEqPair.eq`
2. `Pair.Insts.CoreCmpPartialEqPair.ne`
3. `Slice.Insts.CoreCmpPartialEqArray.eq`
4. `Slice.Insts.CoreCmpPartialEqArray.ne`
5. `alloc.vec.Vec.Insts.CoreDefaultDefault.default`
6. `core.array.Array.map`
7. `core.mem.take`
8. `core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt`
9. `core.ops.range.Range.Insts.CoreCloneClone.clone`
10. `core.option.Option.Insts.CoreCmpPartialEqOption.eq`
11. `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual`
12. `core.option.Option.Insts.CoreOpsTry_traitTry.branch`
13. `core.result.Result.unwrap_or_else`

### 3b. Completeness-Link Headlines (`4` `emitted_*` / `emitted_*_adopted` Theorems)

- **Status**: **BLOCKED (out-of-scope edge)** — `CpAlignFinalComposed` and `CpAlignFinalAdopted` depend transitively on `AspisBlitzRustConvW5Campaign` (`rule = sound-only`, layer 259, not in `pn-joint-20261208` because `pn-joint` stopped at the 39 privacy targets). Per scope rules, `AspisBlitzRustConvW5Campaign` was not edited.
- Every unblocked completeness-link prerequisite (`CpLink*`, `CpTrace*`, `CpVerifTerm*`, `CpVerifTerminal`, `CpVerifReverse*`, `CpAlignEmittedRun`, `CpAlignHeader`, `CpAlignPreludeCoins`, `CpAlignComposed`, `CpAlignSemMask`, `CpAlignTranscriptSeq`, `CpAlignZeroPadAccept`, `CpAlignModelSem*`, `CpAlignModelOpen*`, `CpAlignModelBytes`, `CpAlignTerminalBridge`) and all 28 `AspisHonest*.lean` model modules are **GREEN** and sealed in `OFFLOADS/pn-privacy-20261208/objects`.

## 4. Environment Check

Executed `tools/pinnext/pinnext_env_check.py` across all 6 headline manifests (`WrapDCore`, `Rel2NonceFile`, `WrapDRel`, `Rel2RelBrowser`, `Rel2RelRust`, `Rel2Exhibit`) plus `CpAlignModelBytes`:

- **`VERDICT=PINNEXT_ENVIRONMENT_OK`** on all 7 manifests.
- **`STALE_CROSS_ROOT_EDGES=0`** on all 7 manifests.
- **`PROVER_ASPIS_ALL_PRESENT=True`**, **`PROVER_ASPIS_FUNS_PREFIX_OK=True`**.
- **Verified `Funs.olean` sha256 prefixes** (all 4 match `TARGET.txt`):
  - `ProverAspis/Funs.olean`: `624b0516845d1b51`
  - `AspisX1/Funs.olean`: `2b07e937b9aba7db`
  - `AspisX2/Funs.olean`: `5dc6a8bd9b81ba95`
  - `WrapD/Funs.olean`: `caf4e1be10254be7`
- **Path roots**: ONLY `OFFLOADS/pn-privacy-20261208/objects`, the 4 sealed base roots from `tools/pinnext/base_paths.txt`, the standard library roots listed there, and the filtered `OFFLOADS/pn-privacy-20261208/unchanged/objects`. Zero unauthorized roots.

## 5. Receipts and Sealed Roots

- **Build host**: `BUILD_USER@BUILD_HOST`, `lane_run.py` rev 7 (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-M7000`, `<= 4` parallel jobs, `>= 16 GiB` free RAM gate, `>= 66 GiB` free disk floor; host stayed around `79–80 GiB` free disk and `56 GiB` available RAM).
- **Compilation receipts (`OFFLOADS/pn-privacy-20261208/RESULTS.tsv`)**:
  - Successful compilation records: `3,942` (`0` OOM / exit `134` or `137`).
  - **Max wall time**: `301.42s` (`AspisRefusalGuard3LU6G36`).
  - **Max peak RSS**: `7,033,180 KiB` (`6.71 GiB`, `AspisRefusalGuard3CloseG36`).
  - **Max swap**: `0`.
  - **Axiom audit (18 quick headlines)**: `exit=0`, `wall=2.31s`, `peak_rss=5,572,304 KiB`, `swap=0`.
- **Sealed roots**:
  1. **Full privacy-lane root**: `OFFLOADS/pn-privacy-20261208/objects` — **4,452** objects, `.sealed = sealed`, `SHA256SUMS` sha256 = `c208b226faa5c454004db0fe82153ebc4c05e3998a3a316271e96d8c00454e2f`.
  2. **Soundness handover snapshot**: `OFFLOADS/pn-privacy-20261208/for-sound/objects` — **2,244** objects (all 39/39 soundness-blocked targets + in-scope deps), `.sealed = sealed`, `SHA256SUMS` sha256 = `f9df5ee06fc12876be671e751a86bb616b016b2406f5ccd2b07bf4ad68abc73f`.
- **Full-root duplicate report** (also recorded in `PNREP-FOR-SOUND.md`):
  - vs `pn-sound-20261208/objects`: `982` overlap — all `982` are hard-linked `joint_imports` with identical sha256 (`0` unexpected).
  - vs `pn-joint-20261208/objects`: `1,114` overlap — `1,110` hard-linked `joint_imports` with identical sha256 + `4` `privacy-only` `WireMulti*` modules (`WireMultiCover`, `WireMultiOneCall`, `WireMultiPrefixPrivacy`, `WireMultiStartPrivacy`) intentionally modified in-scope for the `ManySpend.WireMultiStartPrivacy.privacy_starts` namespace clash rename (`0` unexpected).
  - vs `pn-custody-20261208/objects`: `128` overlap — all `128` are hard-linked `joint_imports` with identical sha256 (`0` unexpected).
  - vs `pn-privacy-20261208/unchanged/objects`: `0` overlap.

## 6. What Stopped and Why

1. **5 dropped `shared` contract modules** (dropped by the soundness lane; their opaque functions no longer exist in any translation):
   - `contracts.CoreArraySliceOps_sliceArrayNe`, `contracts.CoreOptionResultCombinators_unwrapOrElse`, `contracts.CoreArraySliceOps_arrayMap`, `contracts.TrustedStd_rangeClone`, `TrustedStd_rangeClone`.
   - No compiled module in `OFFLOADS/pn-privacy-20261208/objects` imports any of them.
2. **1 out-of-scope `sound-only` stop (`AspisBlitzRustConvW5Campaign`, layer 259)**:
   - Fails on the 4 dropped verifier contracts; not present in `pn-joint-20261208` because `pn-joint` stopped at the 39 privacy targets.
   - Blocks `30` downstream modules in `comp`: `12` `sound-only` (`AspisBlitzRustEmbFinal`, `AspisBlitzRustBadCoupling`, `AspisBlitzRustBadCircle`, `AspisBlitzRustFinalCoupling`, `AspisBlitzRustFinal`, `AspisBlitzRustAllocFilter`, `AspisBlitzRustAllocLeaf`, `AspisBlitzRustAllocTail`, `AspisBlitzRustAllocSemantic`, `AspisBlitzRustAllocFinal`, `AspisBlitzRustCleanFilter`, `AspisBlitzRustCleanSemantic`) and `18` `completeness-link` (`CpVerifMain`, `CpRowsDerivations`, `CpRowsCircle`, `CpRowsDigest`, `CpRowsSemantic`, `CpRowsPrepare`, `CpRowsMain`, `CpAlignStage24Weights`, `CpAlignStage24Codecs`, `CpAlignStage24Query`, `CpAlignStage24Pub`, `CpAlignStage24Vecs`, `CpAlignStage24Core`, `CpAlignStage24Pre`, `CpAlignStage24`, `CpAlignFinalHelpers`, `CpAlignFinalComposed`, `CpAlignFinalAdopted`).
   - Now that `OFFLOADS/pn-privacy-20261208/for-sound/objects` is sealed, `gm-pnjoint` can finish the soundness lane and unblock `AspisBlitzRustConvW5Campaign`, after which only the 18 remaining `completeness-link` modules need repair/compilation.

## 7. What Was Not Done

- Did not edit any out-of-scope module (`sound-only`, `fund-v3`, `redirect-page-function`, or non-relayer `shared`).
- Did not compile or audit the 4 completeness-link `emitted_*` headlines (`CpAlignFinalComposed`, `CpAlignFinalAdopted`) because they are blocked by out-of-scope `AspisBlitzRustConvW5Campaign`.
- Did not push to `origin` (only to `archive:wip/privacy/pn-repair`).
- Did not build on the Mac or compile against any default-prover translation.

## 8. Completion of the 31 Blocked `comp` Modules (`gm-pnrep31`)

- **Joint-root import (`OFFLOADS/pn-joint-20261208/objects`, `SHA256SUMS` sha256 verified `c038843ec94e1403f5ff830c08d03de5842be6ff69470b695b9a715c94e42158`, archive `wip/sound/pn-joint` `a96c0c2ac0e`)**:
  - Unsealed `OFFLOADS/pn-privacy-20261208/objects` to add `AspisBlitzRustConvW5Campaign` and its closure; `for-sound/objects` was left untouched (`SHA256SUMS` sha256 `f9df5ee06fc12876be671e751a86bb616b016b2406f5ccd2b07bf4ad68abc73f`).
  - Hard-linked **13** new `sound-only` objects (`AspisBlitzRustConvW5Campaign`, `AspisBlitzRustEmbFinal`, `AspisBlitzRustBadCoupling`, `AspisBlitzRustBadCircle`, `AspisBlitzRustFinalCoupling`, `AspisBlitzRustFinal`, `AspisBlitzRustAllocFilter`, `AspisBlitzRustAllocLeaf`, `AspisBlitzRustAllocTail`, `AspisBlitzRustAllocSemantic`, `AspisBlitzRustAllocFinal`, `AspisBlitzRustCleanFilter`, `AspisBlitzRustCleanSemantic`).
  - **1,436** objects in the closure were already present and byte-identical.
  - **3** `sound-only` objects differed in bytes (`AspisBlitzRustCampModelBridge`, `AspisBlitzRustCampW2Simulator`, `AspisBlitzRustEmbReplay`): replaced with the joint root's copies. **0** privacy-lane (`in_priv`) modules imported them; the 7 transitively affected modules in `priv_obj` were all `sound-only` (and the 5 downstream `sound-only` modules in `priv_obj` were already byte-identical to `pn-joint`).
- **Compilation & Kind-3 repairs (`18 / 18` `completeness-link` modules GREEN; `3,735 / 3,735` non-dropped `comp` GREEN)**:
  - Repaired **15** `.lean` files under `proofs/completeness/real-prover-link/` strictly by Kind 3 (removing eliminated opaque stdlib-row hypotheses and `contractOptEqU64_of_x1OptionEqU64` in `CpAlignFinalAdopted.lean`): `CpVerifMain.lean`, `CpRowsDerivations.lean`, `CpRowsCircle.lean`, `CpRowsSemantic.lean`, `CpRowsPrepare.lean`, `CpRowsMain.lean`, `CpAlignStage24Codecs.lean`, `CpAlignStage24Vecs.lean`, `CpAlignStage24Pub.lean`, `CpAlignStage24Core.lean`, `CpAlignStage24Pre.lean`, `CpAlignStage24.lean`, `CpAlignFinalHelpers.lean`, `CpAlignFinalComposed.lean`, `CpAlignFinalAdopted.lean`.
  - Max wall among the 18 newly compiled modules: `8.39s` (`CpAlignStage24Pub`), max peak RSS: `6,519,464 KiB` (`CpAlignFinalComposed`), swap: `0`.
- **Environment check (`tools/pinnext/pinnext_env_check.py`)**:
  - `VERDICT=PINNEXT_ENVIRONMENT_OK` and `STALE_CROSS_ROOT_EDGES=0` on all 8 manifests (`WrapDCore`, `Rel2NonceFile`, `WrapDRel`, `Rel2RelBrowser`, `Rel2RelRust`, `Rel2Exhibit`, `CpAlignFinalComposed`, `CpAlignFinalAdopted`).
- **4 Completeness-Link Headlines (`docs/privacy/PNREP-AXIOMS-comp.json`, vs `docs/completeness/CPQUICK-PROBE.md` / `CPQUICK-AXIOMS.json`)**:
  - Axiom audit (`lane_run.py audit`, rev 7; `exit=0`, `wall=2.42s`, `peak_rss=6,459,300 KiB`, `swap=0`): **0** `sorryAx`, **0** `Lean.ofReduceBool`, **0** `Lean.trustCompiler`, **0** added axioms.

| Headline theorem | Conclusion vs `CPQUICK-PROBE` | Disappeared hypotheses (Kind 3) | Non-std axioms before -> after |
| --- | --- | --- | ---: |
| `CpAlign.emitted_freshWallet_complete_and_x1_verifies_transfer` | character-identical (2,523 chars) | 22 (`mapRow`, `hpair`, `mt1`, `mt2`, `mt3`, `hmap`, `hclone`, `hopt64`, `hunwrap`, `hmapQ`, `hPairNe`, `ContractNe`, `ContractMap`, `ContractUnwrap`, `ContractClone`, `ContractOpt`, `hNePA`, `hUnwrapPA`, `hMapPA`, `hClonePA`, `hOptEqPA`, `hOptEqX1`) | `51 -> 32` (-19) |
| `CpAlign.emitted_freshWallet_complete_and_x1_verifies_withdrawal` | character-identical (2,523 chars) | same 22 | `51 -> 32` (-19) |
| `CpAlign.emitted_freshWallet_complete_and_x1_verifies_transfer_adopted` | character-identical (2,523 chars) | 20 (`mapRow`, `hpair`, `mt1`, `mt2`, `mt3`, `hmap`, `hclone`, `hopt64`, `hunwrap`, `hmapQ`, `hPairNe`, `ContractNe`, `ContractMap`, `ContractUnwrap`, `ContractClone`, `hNePA`, `hUnwrapPA`, `hMapPA`, `hOptEqX1`) | `51 -> 32` (-19) |
| `CpAlign.emitted_freshWallet_complete_and_x1_verifies_withdrawal_adopted` | character-identical (2,523 chars) | same 20 | `51 -> 32` (-19) |

  - **19 non-standard axioms eliminated**: `AspisX1.Slice.Insts.CoreCmpPartialEqArray.{eq,ne}`, `AspisX1.core.array.Array.map`, `AspisX1.core.ops.range.Range.Insts.CoreCloneClone.clone`, `AspisX1.core.option.Option.Insts.CoreCmpPartialEqOption.eq`, `AspisX1.core.result.Result.unwrap_or_else`, `Pair.Insts.CoreCmpPartialEqPair.{eq,ne}`, `Slice.Insts.CoreCmpPartialEqArray.{eq,ne}`, `alloc.vec.Vec.Insts.CoreDefaultDefault.default`, `core.array.Array.map`, `core.mem.take`, `core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt`, `core.ops.range.Range.Insts.CoreCloneClone.clone`, `core.option.Option.Insts.CoreCmpPartialEqOption.eq`, `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual`, `core.option.Option.Insts.CoreOpsTry_traitTry.branch`, `core.result.Result.unwrap_or_else`.
- **Resealed full root**: `OFFLOADS/pn-privacy-20261208/objects` — **4,483** objects, `.sealed = sealed`, `SHA256SUMS` sha256 = `d2582a43cc1c74f5196dda0fb4e53adfe90c8904182f7cdb263c908aa8d1bf43`.
