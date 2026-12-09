# PN-JOINT Result (`gm-pnjoint`) — FINAL (Round 1 + Resume Round)

**VERDICT**: **100% GREEN AND SEALED** — All `1,248 / 1,248` newly compiled in-scope modules GREEN (`880 / 880` Round 1 + `368 / 368` Resume Round: `916 sound-only`, `169 fund-v3`, `85 completeness`, `78 redirect-page-function`; `246` modules repaired total: `157` Round 1 + `89` Resume Round; `0` failed, `0` blocked, `0` OOM, `0` swap). All `3,956 / 3,956` in-scope modules of `SELECTION-PIN-NEXT.tsv` (excluding the 12 dropped contract modules) are present and verified in `OFFLOADS/pn-joint-20261208/objects` (`9,995` `.olean`, `VERDICT=PNJOINT_ENVIRONMENT_OK`, `SHA256SUMS` sha256 `c038843ec94e1403f5ff830c08d03de5842be6ff69470b695b9a715c94e42158`). Soundness campaign headlines (`AspisBlitzRustCleanFinal`, `AspisBlitzRustFinal`, `AspisBlitzRustEmbFinal`, `AspisBlitzRustAllocFinal`, `AspisBlitzRustNV5Consistent`), all `12 / 12` `redirect-page-function` headlines (`HEADLINES-REDIRECT-PAGE.tsv`), custody headlines (`FundAxiomsV14`, `PoolV2CarrierAudit`), completeness headlines (`AspisHonestConcreteFullCompleteG32`, `AspisRefusalRealG34`, `G37WalletLinkNamed`), and both re-derived numbers (`1111` verifier reads and `1526` page post-processing reads) are GREEN with `0` forbidden axioms.

TARGET: pin-next 20261208; Rust 61f7a4126a5; prover build QUICK only; ProverAspis/Funs.lean sha256 7d045d7a5aa35fcf51939de3b154f706b53df2dd864d28d101181fc5052cfbef; ProverAspis/Funs.olean sha256 prefix 624b0516845d1b51; AspisX1/Funs.lean sha256 a29cb39935ac1d924d61aab55d402cee03851bb18dd975d4d6315f836d0bc14a; AspisX1/Funs.olean prefix 2b07e937b9aba7db; AspisX2/Funs.olean prefix 5dc6a8bd9b81ba95; WrapD/Funs.olean prefix caf4e1be10254be7; claims are about the 32-bit (wasm32) page build.

## 1. Merge Record

All source roots were verified (`sha256sum -c SHA256SUMS`) and hard-linked (`ln`, zero copies, zero overwrites) into `OFFLOADS/pn-joint-20261208/objects` with strict duplicate checking (`0` duplicates at every step):

| Source root | Role / Receipt | Verified `SHA256SUMS` digest | `.olean` linked | Duplicates |
| --- | --- | --- | ---: | ---: |
| `OFFLOADS/pn-sound-20261208/objects` | Soundness lane Round 1 | `73fd1746ae46de0f4bfb10e8500d61a5d97d5276b5265c256e1d18b29444be46` | 1,114 | 0 |
| `OFFLOADS/pn-custody-20261208/objects` | Custody/completeness lane | `ce2819583b1033798976973fe8eef1046a59e739b14d09efb362e866533f0d5b` | 144 | 0 |
| `OFFLOADS/pn-sound-20261208/unchanged/objects` | Unchanged pin-next objects | verified clean | 4,578 | 0 |
| **Compiled in `gm-pnjoint` Round 1** | Bands 1–5 (`L0..L201`, `joint_free`, commit `d76e22a9722`) | `9b97d2343216939c0db9ec143fc2cf961476da4aa46b5802c06993b43e85535d` | 880 | 0 |
| `OFFLOADS/pn-privacy-20261208/for-sound/objects` | Privacy handover (`pnjoint.PRIV-GO`, `PNREP-FOR-SOUND.md`, rev `70aa0d845b2`) | `f9df5ee06fc12876be671e751a86bb616b016b2406f5ccd2b07bf4ad68abc73f` | 2,244 | 0 |
| `OFFLOADS/pn-privacy-20261208/objects` (redirect deps) | Out-of-scope privacy/prover deps for `redirect-page-function` (`PNREP-FOR-SOUND.md` Sec 4, rev `6434c76c925`) | `c208b226faa5c454004db0fe82153ebc4c05e3998a3a316271e96d8c00454e2f` | 667 | 0 |
| **Compiled in `gm-pnjoint` Resume Round** | Waves 1–12 (`L0..L72`, commit `93671802360`) | — | 368 | 0 |
| **Final sealed root** | `OFFLOADS/pn-joint-20261208/objects` | `c038843ec94e1403f5ff830c08d03de5842be6ff69470b695b9a715c94e42158` | **9,995** | **0** |

Breakdown by `SELECTION-PIN-NEXT.tsv` rule of objects accepted from the privacy runs (not recompiled; `PNREP-FOR-SOUND.md` serves as their receipt):
- `OFFLOADS/pn-privacy-20261208/for-sound/objects` (`2,244` objects): `1,494 privacy-only`, `3 privacy-quick-override`, `345 shared`, `402 sound-only` (the `402 sound-only` and `345 shared` modules were compiled by the privacy run on top of `9b97d234…535d` and accepted without recompilation per `pnjoint.PRIV-GO`).
- `OFFLOADS/pn-privacy-20261208/objects` (`667` redirect-page-function privacy deps): `529 prover-rust-chain`, `84 privacy-only`, `23 privacy-real-prover`, `18 privacy-redirect-support`, `13 privacy-quick-only` (`0` overlap with `pn-joint`; none of the 3 renamed `WireMulti*` files were needed or linked).

Git worktree base: `52aa261d360` (`d3ba2fe6fae` merged with `c99b6a1d881`). Round 1 tip: `d76e22a9722`. Resume-round repair commit: `93671802360`.

## 2. Environment Check

Final check run via `tools/pnjoint/pnjoint_env_check.py` after all `368 / 368` resume-round modules compiled:

```text
PREFIX AspisX1.Funs: ok=True expected=2b07e937b9aba7db got=2b07e937b9aba7db root=OFFLOADS/codex-rust-next-fix-20261208/pin/base-verifier/objects
PREFIX AspisX2.Funs: ok=True expected=5dc6a8bd9b81ba95 got=5dc6a8bd9b81ba95 root=OFFLOADS/codex-rust-next-fix-20261208/pin/base-pool/objects
PREFIX ProverAspis.Funs: ok=True expected=624b0516845d1b51 got=624b0516845d1b51 root=OFFLOADS/codex-rust-next-fix-20261208/pin/base-prover-quick/objects
PREFIX WrapD.Funs: ok=True expected=caf4e1be10254be7 got=caf4e1be10254be7 root=OFFLOADS/codex-rust-next-fix-20261208/pin/base-wrapd/objects
OWN_OBJECTS=9995 TRANSITIVE_TOTAL=10013
  ROOT OFFLOADS/codex-rust-next-fix-20261208/pin/base-pool/objects: 4
  ROOT OFFLOADS/codex-rust-next-fix-20261208/pin/base-prover-quick/objects: 4
  ROOT OFFLOADS/codex-rust-next-fix-20261208/pin/base-verifier/objects: 6
  ROOT OFFLOADS/codex-rust-next-fix-20261208/pin/base-wrapd/objects: 4
  ROOT OFFLOADS/pn-joint-20261208/objects: 9995
SHARED_TOP_LEVEL_DIRS=0
STALE_CROSS_ROOT_EDGES=0
MULTI_ROOT_MODULES=0
VERDICT=PNJOINT_ENVIRONMENT_OK
```

## 3. Soundness Campaign Headlines (`origin/main` `61abe449c8f` vs `93671802360`)

Every soundness campaign headline conclusion is **character-identical** to `origin/main` (`61abe449c8f`). Only eliminated opaque verifier stdlib hypotheses (kind 3) were removed; `CoreIteratorAny.chunksExactU8` and `AllocatorABICompilerSourceToELF.tryReserveExact` stay.

| Module | Theorem | Conclusion vs `61abe449c8f` | Hypotheses removed (kind 3) & Rust rewrite | `#print axioms` (non-std / forbidden) |
| --- | --- | --- | --- | --- |
| `AspisBlitzRustCleanFinal` | `AspisBlitzRustClean.rust_campaign_soundness_final` | Character-identical | `sliceArrayNe` (MP-1), `arrayMap` (A-1), `unwrapOrElse` (B-5), `rangeClone` (B-4) | 16 / 0 |
| `AspisBlitzRustCleanFinal` | `AspisBlitzRustClean.rust_campaign_soundness_split_filter3_clean` | Character-identical | `sliceArrayNe`, `arrayMap`, `unwrapOrElse`, `rangeClone` | 16 / 0 |
| `AspisBlitzRustFinal` | `AspisBlitzRustFinal.rust_campaign_soundness` | Character-identical | `sliceArrayNe`, `arrayMap`, `unwrapOrElse`, `rangeClone` | 16 / 0 |
| `AspisBlitzRustFinal` | `AspisBlitzRustFinal.rust_campaign_soundness_d4` | Character-identical | `sliceArrayNe`, `arrayMap`, `unwrapOrElse`, `rangeClone` | 16 / 0 |
| `AspisBlitzRustEmbFinal` | `AspisBlitzRustEmb.rust_campaign_soundness_conditional` | Character-identical | `sliceArrayNe`, `arrayMap`, `unwrapOrElse`, `rangeClone` | 16 / 0 |
| `AspisBlitzRustAllocFinal` | `AspisBlitzRustAlloc.rust_campaign_soundness_noalloc` | Character-identical | `sliceArrayNe`, `arrayMap`, `unwrapOrElse`, `rangeClone` | 16 / 0 |
| `AspisBlitzRustAllocFinal` | `AspisBlitzRustAlloc.rust_campaign_soundness_d4_noalloc` | Character-identical | `sliceArrayNe`, `arrayMap`, `unwrapOrElse`, `rangeClone` | 16 / 0 |
| `AspisBlitzRustNV5Consistent` | `AspisBlitzRustNV.rust_verifier_nonvacuous_real` | Character-identical | `sliceArrayNe`, `arrayMap`, `unwrapOrElse`, `rangeClone`, `OptionSliceU8EqPositive` (S2-1), `StdOpaqueRealSpec` (S2-1/S2-2/S2-6) | 16 / 0 |

All 10 eliminated `AspisX1/FunsExternal.lean` axioms (`Shared0Slice/Slice.CoreCmpPartialEqArray.{eq,ne}`, `Array.map`, `Range.clone`, `Result.unwrap_or_else`, `Option.eq`, `Slice.first`, `OptionShared0T.copied`, `Slice.starts_with`, `Result.clone`) are absent from every audited headline's `#print axioms`.

## 4. Redirect-Page-Function Headlines (`HEADLINES-REDIRECT-PAGE.tsv`, `61abe449c8f` vs `93671802360`)

All `12 / 12` rows of `build/proofs/selection/HEADLINES-REDIRECT-PAGE.tsv` compiled GREEN and retain **character-identical** conclusions vs `origin/main` (`61abe449c8f`), with all eliminated verifier (`4` rows) and prover (`8` rows: `arrayMapProver`, `pairUsizeEqProver`, `StdMemTakeVecM31Total`, `StdMemTakeArrVecM31Total`, `StdMemTakeVecQM31Total`, `StdRangeCloneUsizeTotal`, `StdOptionEqU64`, `StdResultUnwrapOrElseCircle`) contracts dropped:

| Module | Theorem | Conclusion vs `61abe449c8f` | Hypotheses removed (kind 3) | `#print axioms` (non-std / forbidden) |
| --- | --- | --- | --- | --- |
| `AspisRRPageOut3Final7` | `redirect_resistance_wallet7_table` | Character-identical | 4 verifier + 8 prover contracts | 41 / 0 |
| `AspisRRPageOut3Final7` | `redirect_resistance_wallet7_compiled` | Character-identical | 4 verifier + 8 prover contracts | 41 / 0 |
| `AspisRRPageOut3Final7` | `redirect_resistance_wallet7_averaged_public_aux` | Character-identical | 4 verifier + 8 prover contracts | 41 / 0 |
| `AspisRRPageOut3Final7Num` | `walletTotalError7_001_le_two_pow_neg100` | Character-identical | None | 0 / 0 |
| `AspisRRPageOut3Final7Num` | `walletTotalError7_002p20_le` | Character-identical | None | 0 / 0 |
| `AspisRRPageOut3Final7Num` | `walletTotalError7_zero_ws_le` | Character-identical | None | 0 / 0 |
| `AspisRRPageOut3Final7Num` | `pfMass_pageOutBudget_le_two_pow_neg52` | Character-identical | None | 0 / 0 |
| `AspisRRPageOut3ContractShape` | `walletTotalError7_linear_bound` | Character-identical | None | 0 / 0 |
| `AspisRRPageOut3ContractShape` | `walletTotalError7_contract_shape` | Character-identical | None | 0 / 0 |
| `AspisRRPageOut3Contract` | `redirect_resistance_wallet7_contract` | Character-identical | 4 verifier + 8 prover contracts | 41 / 0 |
| `AspisRRPageOut3Contract` | `redirect_resistance_wallet7_contract_compiled` | Character-identical | 4 verifier + 8 prover contracts | 41 / 0 |
| `AspisRRPageOut3Contract` | `redirect_resistance_wallet7_contract_averaged_public_aux` | Character-identical | 4 verifier + 8 prover contracts | 41 / 0 |

## 5. Two Re-Derived Numbers (`1111` and `1526`)

### 5.1 Verifier Hash Reads per Submission (`1111`) and `Q + k * 1111` Campaign Wrappers
- **Model-level per-submission bound** (unchanged): `proofs/soundness/verifier-and-pool/AspisR33Protocol.lean:258` (`136 + 975 = 1111`), `AspisR33Experiment.lean:112`, `AspisRec40CallBudgetAspis.lean:29`.
- **Campaign-level `Q + k * 1111` wrappers compiled GREEN against pin-next `AspisX1`**:
  - `proofs/soundness/rust-verifier/src/AspisBlitzRustConvW5Campaign.lean:30,38` (`modelOnImage_reads` `≤ 1111`, `rust_campaign_coupling` with `kappa (Q + k * 1111)`).
  - `proofs/soundness/rust-verifier/src/AspisBlitzRustEmbFinal.lean:61,394,426` (`paddedModel_reads`, `embed_reads`, `rust_campaign_soundness_conditional` with `Q + k * 1111`).
  - `proofs/soundness/rust-verifier/src/AspisBlitzRustFinal.lean:126,175,328` (`rust_campaign_soundness`, `rust_campaign_soundness_split`, `rust_campaign_soundness_d4`).
  - `proofs/soundness/rust-verifier/src/AspisBlitzRustAllocFinal.lean:100,284,312` (`rust_campaign_soundness_split_filter3`, `rust_campaign_soundness_noalloc`, `rust_campaign_soundness_d4_noalloc`).
  - `proofs/soundness/rust-verifier/src/AspisBlitzRustCleanFinal.lean:26,194` (`rust_campaign_soundness_split_filter3_clean`, `rust_campaign_soundness_final`).
- **Verdict on `1111`**: **Still holds (`136 + 975 = 1111`), cannot be tightened from this pin.** Only kind-3 dropped-contract removals were needed in the wrappers; no oracle/hash read was added or removed in `AspisX1`.

### 5.2 Page Post-Processing Reads (`1526`)
- **Re-derived against re-emitted `WrapD` (sha256 prefix `caf4e1be10254be7`) and `AspisX1`**:
  - `proofs/redirect-resistance/page-function/AspisRRPageOutCore.lean:171` (`pageOutBudget`: adds `1526 * b.calls` post-processing work).
  - `proofs/redirect-resistance/page-function/AspisRRPageOut3Call.lean:1-1137` (`preparePackedFromView_obic_nonDead_35`, `1526` post-processing read bound): compiled GREEN against re-emitted `WrapD` with **zero** changes to the read-budget proof.
  - `proofs/redirect-resistance/page-function/AspisRRPageOut3PrepProg.lean:3261` (`queries_walletPostProg7_le` `≤ pubFinishQueriesCore`), `AspisRRPageOut3Sim7.lean:884,1075`, `AspisRRPageOut3Final7.lean:420,650,1025,1190,1325`, `AspisRRPageOut3Final7Num.lean` (`walletTotalError7_*` and `pfMass_pageOutBudget_le_two_pow_neg52`).
- **Verdict on `1526`**: **Still holds unchanged against the re-emitted `WrapD` (`caf4e1be10254be7`)**; only dropped prover/verifier stdlib contracts were removed in the call-level wrappers.

## 6. Custody & Completeness Headlines

### 6.1 Custody Headlines (`origin/main` `61abe449c8f` vs `aaeed30df46` / `93671802360`)
All `100` theorems in `FundAxiomsV14` and `39` theorems in `PoolV2CarrierAudit` remain GREEN with character-identical conclusions and `0` forbidden axioms (unchanged from Round 1; see Round 1 table in `d76e22a9722`).

### 6.2 Completeness Headlines (`d76e22a9722` vs `93671802360`)
All `85 / 85` in-scope completeness modules compiled GREEN:
- `AspisHonestConcreteFullCompleteG32.completeness_wallet_full`: **all 3** external Aeneas stdlib contracts (`ContractMap`, `ContractClone`, `ContractOpt`) removed (kind 3); conclusion unchanged (`CompletenessWallet D (honestEventsFull slicer ms) (byteOutputFull slicer) (auditW15 decodeAttempt) refusingW17`), `0` forbidden axioms.
- `AspisRefusalRealG34.real_eightAttempt_refusal_bound`: character-identical, `0` non-standard axioms, `0` forbidden axioms.
- `G37WalletLinkNamed.compileReturn32_to_walletHonest20_named`: character-identical, `5` non-standard axioms (Slice chunks/iter only), `0` forbidden axioms.

## 7. Statement Changes Summary (Resume Round — All Kind 3 Hypothesis Narrowing Only)

- Dropped `AspisContracts.CoreArraySliceOps.sliceArrayNe`, `AspisContracts.CoreArraySliceOps.arrayMap`, `AspisContracts.CoreOptionResultCombinators.unwrapOrElse`, `AspisContracts.TrustedStd.rangeClone` from all remaining `AspisBlitzRust*`, `AspisHonest*`, and `AspisRR*` modules.
- Dropped `AspisRefine.TransitionW11.ContractOptEqU64` (`Option<u64>::eq`, A-19) from `AspisHonestTransitionW11` and all 20 downstream `AspisHonest*` completeness modules.
- Dropped `OptionSliceU8EqPositive`, `EntryStdOpaquePositive`, and `StdOpaqueRealSpec` (`Option::eq`, `Slice::first`, `Result::clone`, S2-1/S2-2/S2-6) from `AspisBlitzRustCleanAccept`, `AspisBlitzRustNV4*`, and `AspisBlitzRustNV5*`.
- Dropped the 10/11 eliminated prover contracts (`arrayMapProver`, `I3.StdArrayMapPointwise19`, `pairUsizeEqProver`, `StdMemTakeVecM31Total`, `StdMemTakeArrVecM31Total`, `StdMemTakeVecQM31Total`, `Pin3Con.StdArrayMapTotal`, `Pin3Con.StdRangeCloneUsizeTotal`, `StdOptionEqU64`, `StdResultUnwrapOrElseCircle`, `ArrayMapQueryWords8`) from `AspisRREmitCallEq`, `AspisRREmitFinal`, `AspisRRPageCore`, `AspisRRPageEquiv`, `AspisRRPageDom`, `AspisRRPageFinal`, and `AspisRRPageOut3*`.

## 8. Repaired Modules — Resume Round (`89` modules: `32 sound-only`, `28 completeness`, `29 redirect-page-function`)

| Layer | Module | Lane | Kind | Summary |
| ---: | --- | --- | --- | --- |
| L7 | `AspisBlitzRustConvW5Campaign` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L8 | `AspisBlitzRustEmbFinal` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L9 | `AspisBlitzRustBadCoupling` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L10 | `AspisBlitzRustBadCircle` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L10 | `AspisHonestTerminalW7` | `completeness` | kind 3 | drop eliminated verifier contracts |
| L11 | `AspisBlitzRustFinalCoupling` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L11 | `AspisHonestTerminalTotalW10` | `completeness` | kind 3 | drop eliminated verifier contracts |
| L12 | `AspisBlitzRustFinal` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L12 | `AspisHonestComposeW8` | `completeness` | kind 3 | drop eliminated verifier contracts |
| L13 | `AspisBlitzRustAllocFilter` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L14 | `AspisBlitzRustAllocLeaf` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L14 | `AspisHonestComposeW9` | `completeness` | kind 3 | drop eliminated verifier contracts |
| L15 | `AspisBlitzRustAllocTail` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L15 | `AspisHonestTransitionW11` | `completeness` | kind 3, kind 4 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts; adapt proof body to pin-next plain code |
| L15 | `AspisRRRustCtxSound` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L16 | `AspisBlitzRustAllocSemantic` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L16 | `AspisHonestComposeW11` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L17 | `AspisBlitzRustAllocFinal` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L17 | `AspisHonestPublicW12` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L18 | `AspisBlitzRustCleanFilter` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L18 | `AspisHonestNonVacuityW12` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L19 | `AspisBlitzRustCleanSemantic` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L19 | `AspisHonestOpeningCausalW13` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L20 | `AspisBlitzRustCleanFinal` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L20 | `AspisHonestOpeningCausalW14` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L20 | `AspisRRRustCtxConv` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L21 | `AspisBlitzRustCleanAccept` | `sound-only` | kind 3, kind 4 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts; adapt proof body to pin-next plain code |
| L21 | `AspisHonestOpeningCausalW15` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L22 | `AspisBlitzRustNV2Statement` | `sound-only` | kind 3, kind 4 | drop eliminated verifier contracts; adapt proof body to pin-next plain code |
| L24 | `AspisBlitzRustNV3Codec2Reg` | `sound-only` | kind 3, kind 4 | drop eliminated verifier contracts; adapt proof body to pin-next plain code |
| L24 | `AspisHonestExplicitAcceptW17` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L25 | `AspisHonestConcreteAttemptW17` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L26 | `AspisBlitzRustNV3B1Ckpt` | `sound-only` | kind 3, kind 4 | drop eliminated verifier contracts; adapt proof body to pin-next plain code |
| L26 | `AspisBlitzRustNV3Codec4Req` | `sound-only` | kind 3, kind 4 | drop eliminated verifier contracts; adapt proof body to pin-next plain code |
| L26 | `AspisHonestConcreteCausalW17` | `completeness` | kind 3 | drop eliminated verifier contracts |
| L26 | `AspisHonestConcreteFullCoreG32` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L26 | `AspisHonestConcreteSoundW17` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L27 | `AspisBlitzRustNV3B2Master` | `sound-only` | kind 3, kind 4 | drop eliminated verifier contracts; adapt proof body to pin-next plain code |
| L27 | `AspisBlitzRustNV3Codec6Late` | `sound-only` | kind 2 | downstream caller/placeholder update |
| L27 | `AspisHonestConcretePrefixW17` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L28 | `AspisBlitzRustNV3B3Lane` | `sound-only` | kind 3, kind 4 | drop eliminated verifier contracts; adapt proof body to pin-next plain code |
| L28 | `AspisHonestConcretePhase1W17` | `completeness` | kind 3 | drop eliminated verifier contracts |
| L28 | `AspisHonestConcreteProviderW17` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L29 | `AspisBlitzRustNV4Defs` | `sound-only` | kind 3 | drop eliminated Option/Slice/Result stdlib contracts |
| L29 | `AspisHonestConcreteFullProviderG32` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L29 | `AspisHonestConcretePhase2aW17` | `completeness` | kind 3 | drop eliminated verifier contracts |
| L30 | `AspisBlitzRustNV4Acct1` | `sound-only` | kind 2 | downstream caller/placeholder update |
| L30 | `AspisBlitzRustNV4Recon` | `sound-only` | kind 2 | downstream caller/placeholder update |
| L30 | `AspisBlitzRustNV4Stmt` | `sound-only` | kind 2 | downstream caller/placeholder update |
| L31 | `AspisBlitzRustNV4Asq8` | `sound-only` | kind 3 | drop eliminated Option/Slice/Result stdlib contracts |
| L31 | `AspisBlitzRustNV4Registry` | `sound-only` | kind 3 | drop eliminated verifier contracts |
| L32 | `AspisBlitzRustNV5Asq8` | `sound-only` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L32 | `AspisHonestConcretePhase3PrepW17` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L33 | `AspisBlitzRustNV5Entry` | `sound-only` | kind 3, kind 4 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts; adapt proof body to pin-next plain code |
| L33 | `AspisHonestConcretePhase3MidW17` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L33 | `AspisHonestConcretePhase3Pre33W17` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L34 | `AspisBlitzRustNV5Final` | `sound-only` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L34 | `AspisHonestConcretePhase3EvalW17` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L35 | `AspisBlitzRustNV5Consistent` | `sound-only` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L35 | `AspisHonestConcretePhase3W17` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L36 | `AspisHonestConcreteFullSpecG32` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L37 | `AspisHonestConcreteFullCompleteG32` | `completeness` | kind 3 | drop eliminated verifier contracts; drop eliminated Option/Slice/Result stdlib contracts |
| L43 | `AspisRRRustJoinCover` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L44 | `AspisRREmitCallEq` | `redirect-page-function` | kind 3 | drop eliminated prover contracts |
| L44 | `AspisRRRustJoinFinal` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L45 | `AspisRRPageCore` | `redirect-page-function` | kind 3 | drop eliminated prover contracts |
| L45 | `AspisRRRustMassSq3` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L46 | `AspisRRThreeFinalTable` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L47 | `AspisRRThreeFinalCompiled` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L48 | `AspisRRThreeFinalAvg` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L49 | `AspisRRAvgDomFinal` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L50 | `AspisRRAuxAvgDom` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L50 | `AspisRRFastDecFinal` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L51 | `AspisRRAuxFastDec` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L51 | `AspisRRIdxFinalTable` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L52 | `AspisRREmitDiverge` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L52 | `AspisRRIdxFinalCompiled` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L52 | `AspisRRPageEquiv` | `redirect-page-function` | kind 3 | drop eliminated prover contracts |
| L53 | `AspisRRIdxFinalAvg` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L53 | `AspisRRPageHop` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts |
| L54 | `AspisRREmitFinal` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts; drop eliminated prover contracts |
| L54 | `AspisRRPageDom` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts; drop eliminated prover contracts |
| L55 | `AspisRRPageFinal` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts; drop eliminated prover contracts |
| L62 | `AspisRRPageOut3Call` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts; drop eliminated prover contracts |
| L63 | `AspisRRPageOut3PrepProg` | `redirect-page-function` | kind 3 | drop eliminated prover contracts |
| L64 | `AspisRRPageOut3Final` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts; drop eliminated prover contracts |
| L68 | `AspisRRPageOut3Sim7Inv` | `redirect-page-function` | kind 3 | drop eliminated prover contracts |
| L69 | `AspisRRPageOut3Final7` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts; drop eliminated prover contracts |
| L72 | `AspisRRPageOut3Contract` | `redirect-page-function` | kind 3 | drop eliminated verifier contracts; drop eliminated prover contracts |

## 7. Every Repaired Module (`157` modules: `114 sound-only`, `43 fund-v3`)

| Layer | Module | Lane | Kind | Summary |
| ---: | --- | --- | --- | --- |
| L2 | `AspisPoolFixedIds` | `sound-only` | kind 3 | drop `poolIsOkAnd` |
| L3 | `AspisPoolPaymentBridge` | `fund-v3` | kind 3 | drop `poolSliceArrayNe` |
| L5 | `AspisPoolPlanWorld` | `sound-only` | kind 3 | drop `poolIsOkAnd` |
| L6 | `AspisPoolStepWorld` | `fund-v3` | kind 3 | drop `poolIsOkAnd` |
| L7 | `AspisPoolPhysicalSettlement` | `fund-v3` | kind 3 | drop `poolIsOkAnd` |
| L10 | `AspisPaymentExperiment19` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L17 | `AspisStateRawMarkerWire8` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L21 | `AspisStateDispatcherLogs5` | `sound-only` | kind 2 | proof-body / caller update for pin-next |
| L60 | `AspisDepositLayer1Statement10` | `fund-v3` | kind 3 | drop `poolSliceArrayNe`; drop `poolIsOkAnd`; drop `poolResultOk`; drop `poolDeposit10` |
| L64 | `AspisDepositClosedGoals12` | `sound-only` | kind 3 | drop `poolSliceArrayNe`; drop `poolDeposit10` |
| L65 | `AspisDeliveryCarrierModel26` | `sound-only` | kind 3 | drop `OptionTry26` |
| L65 | `AspisDepositMasterEnvironment12` | `sound-only` | kind 2, kind 3 | drop `poolIsOkAnd`; update `Fixed10` projection |
| L66 | `AspisDeliveryCarrierCheck26` | `sound-only` | kind 3 | drop `OptionTry26` |
| L67 | `AspisDepositLoadEnvironment13` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; drop `poolIsOkAnd`; drop `poolDeposit10` |
| L68 | `AspisDeliveryCarrierRequire26` | `sound-only` | kind 3 | drop `OptionTry26` |
| L68 | `AspisDepositLoadRelative13` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; drop `poolIsOkAnd`; drop `poolDeposit10`; update `Fixed10` projection |
| L69 | `AspisDepositLoadWrite13` | `sound-only` | kind 3 | drop `poolSliceArrayNe`; drop `poolIsOkAnd`; drop `poolDeposit10` |
| L69 | `AspisDepositPageFrontier13` | `fund-v3` | kind 3 | drop `poolSliceArrayNe`; drop `poolDeposit10` |
| L70 | `AspisDepositRows14` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; drop `poolIsOkAnd`; drop `poolDeposit10`; `five_premises_from_fixed14` `.2.2.2.2` -> `.2` |
| L84 | `AspisPoolHashRequestDecode2` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L85 | `AspisPoolHashRequestFinding2` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L86 | `AspisDepositRequestOne14` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L86 | `AspisPoolHashRequest14` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L87 | `AspisDepositLoad14` | `sound-only` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2`; update `Fixed10` projection |
| L88 | `AspisDepositSelect14` | `fund-v3` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2` |
| L88 | `AspisPoolHashPageLoop3` | `sound-only` | kind 3, kind 4 | drop `poolDeposit10` |
| L89 | `AspisPoolHashPageDecode3` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; drop `poolDeposit10`; `compare_self3` -> `full_slice2, slice_ne_self2` |
| L90 | `AspisDepositPlan14` | `fund-v3` | kind 2 | update `Fixed10` projection |
| L91 | `AspisPoolHashIdentityDecode3` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; `compare_self3` -> `full_slice2, slice_ne_self2` |
| L94 | `AspisPoolHashPolicyDecode3` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; `compare_self3` -> `full_slice2, slice_ne_self2` |
| L101 | `AspisPoolHashMasterDecode3` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; `compare_self3` -> `full_slice2, slice_ne_self2` |
| L105 | `AspisPoolHashTreeDecode3` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; `compare_self3` -> `full_slice2, slice_ne_self2` |
| L107 | `AspisPoolHashLaneDecode3` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; `compare_self3` -> `full_slice2, slice_ne_self2` |
| L108 | `AspisPoolHashLaneBridge3` | `sound-only` | kind 2 | proof-body / caller update for pin-next |
| L110 | `AspisPoolHashEntry3` | `sound-only` | kind 2 | proof-body / caller update for pin-next |
| L117 | `AspisPoolHashCoherentConsumers3` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L120 | `AspisDepositRelativeWitness15` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L120 | `AspisPoolHashLaneRejection3` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L121 | `AspisPoolHashLane3` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L121 | `AspisWithdrawComputationGoals18` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L122 | `AspisPoolHashClosed3` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L122 | `AspisWithdrawComputationCorrection18` | `sound-only` | kind 3 | drop `poolOptionU64Eq18`; drop `poolSliceArrayNe` |
| L123 | `AspisGenesisTargets27` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L123 | `AspisPoolHashWithdrawalRequest4` | `sound-only` | kind 2 | proof-body / caller update for pin-next |
| L123 | `AspisWithdrawEncodingGoals18` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L124 | `AspisRolloverTargets30` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L124 | `AspisWithdrawCheckpoint19` | `sound-only` | kind 2, kind 3 | drop `poolIsOkAnd`; update `Fixed10` projection |
| L125 | `AspisWithdrawLane19` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; drop `poolIsOkAnd`; `compare_self3` -> `full_slice2, slice_ne_self2`; update `Fixed10` projection |
| L126 | `AspisWithdrawLoad19` | `sound-only` | kind 2, kind 3 | drop `poolIsOkAnd`; update `Fixed10` projection |
| L127 | `AspisGenesisLoad28` | `sound-only` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2`; update `Fixed10` projection |
| L127 | `AspisRolloverPageDecode30` | `sound-only` | kind 3, kind 4 | drop `poolDeposit10` |
| L128 | `AspisGenesisSelect28` | `fund-v3` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2` |
| L128 | `AspisPoolHashCheckpointCodec4` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; `compare_self3` -> `full_slice2, slice_ne_self2` |
| L128 | `AspisRolloverPageValidate30` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; drop `poolDeposit10`; `compare_self3` -> `full_slice2, slice_ne_self2` |
| L132 | `AspisRolloverLoad30` | `sound-only` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2`; update `Fixed10` projection |
| L132 | `AspisWithdrawPage20` | `sound-only` | kind 2, kind 3 | drop `poolIsOkAnd`; update `Fixed10` projection |
| L133 | `AspisRolloverSelect30` | `fund-v3` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2` |
| L134 | `AspisRolloverPrepare30` | `fund-v3` | kind 2 | update `Fixed10` projection |
| L134 | `AspisWithdrawLayout20` | `fund-v3` | kind 3 | drop `ObsThen20` |
| L136 | `AspisWithdrawRelativeLayout20` | `fund-v3` | kind 3 | drop `ObsThen20` |
| L138 | `AspisWithdrawMarkerAddress21` | `sound-only` | kind 2 | update `Fixed10` projection |
| L140 | `AspisWithdrawSettle21` | `fund-v3` | kind 2 | update `Fixed10` projection |
| L140 | `AspisWithdrawTokenPlan21` | `fund-v3` | kind 2, kind 3 | drop `poolIsOkAnd`; update `Fixed10` projection |
| L143 | `AspisWithdrawNextBoundary21` | `sound-only` | kind 3 | drop `poolOptionU64Eq18` |
| L143 | `AspisWithdrawRegistry21` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; update `Fixed10` projection |
| L144 | `AspisPoolHashRegistryFinding4` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L146 | `AspisWithdrawCarrierObs26` | `sound-only` | kind 3 | drop `OptionTry26` |
| L146 | `AspisWithdrawJointTail21` | `fund-v3` | kind 2 | update `ObsLayout` projection |
| L146 | `AspisWithdrawRegistryAuth25` | `sound-only` | kind 2 | update `Fixed10` projection |
| L147 | `AspisPoolHashRegistryDecode4` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; `compare_self3` -> `full_slice2, slice_ne_self2` |
| L147 | `AspisWithdrawCarrierObs31` | `sound-only` | kind 3 | drop `OptionTry26` |
| L149 | `AspisPoolHashRegistryCorrected4` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; `compare_self3` -> `full_slice2, slice_ne_self2` |
| L150 | `AspisWithdrawContinuationGoals22` | `sound-only` | kind 2, kind 3 | drop `poolOptionU64Eq18`; update `Fixed10` projection |
| L151 | `AspisRolloverWhole30` | `fund-v3` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2` |
| L151 | `AspisRolloverWhole33` | `fund-v3` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2` |
| L152 | `AspisRolloverOwnedLoad34` | `sound-only` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2`; update `Fixed10` projection |
| L152 | `AspisWithdrawLoad22` | `sound-only` | kind 2 | update `Fixed10` projection |
| L154 | `AspisRolloverOwnedSelect34` | `fund-v3` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2` |
| L156 | `AspisWithdrawRelativePrefix22` | `fund-v3` | kind 2 | update `ObsLayout` projection |
| L157 | `AspisGenesisSysLoad38` | `sound-only` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2`; update `Fixed10` projection |
| L158 | `AspisWithdrawComplete22` | `fund-v3` | kind 2 | update `ObsPrepare` projection |
| L159 | `AspisGenesisSysSelect38` | `fund-v3` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2` |
| L159 | `AspisWithdrawComplete25` | `fund-v3` | kind 2 | update `ObsPrepare` projection |
| L159 | `AspisWithdrawPureValues22` | `sound-only` | kind 2, kind 3 | drop `poolOptionU64Eq18`; update `Fixed10` projection |
| L160 | `AspisGenesisSysPrepare38` | `fund-v3` | kind 2 | update `Fixed10` projection |
| L160 | `AspisWithdrawRelativeWitness22` | `sound-only` | kind 2, kind 3 | drop `poolOptionU64Eq18`; update `Fixed10` projection |
| L161 | `AspisGenesisSysPrepare39` | `fund-v3` | kind 2 | update `Fixed10` projection |
| L162 | `AspisRolloverPrepare40` | `fund-v3` | kind 2 | update `Fixed10` projection |
| L164 | `AspisWithdrawCoherentValues22` | `sound-only` | kind 2, kind 3 | drop `poolOptionU64Eq18`; update `Fixed10` projection |
| L165 | `AspisWithdrawAddresses24` | `sound-only` | kind 2 | update `Fixed10` projection |
| L165 | `AspisWithdrawCoherentWitness22` | `sound-only` | kind 2, kind 3 | drop `poolOptionU64Eq18`; update `Fixed10` projection |
| L166 | `AspisPoolHashNextLane4` | `sound-only` | kind 2 | proof-body / caller update for pin-next |
| L166 | `AspisWithdrawEntryCounter24` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L167 | `AspisWithdrawLayout24` | `fund-v3` | kind 3 | drop `poolThenSomeUsize24` |
| L169 | `AspisGenesisSysWhole38` | `fund-v3` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2` |
| L169 | `AspisPoolHashLateEncode4` | `sound-only` | kind 3 | drop `poolOptionU64Eq18` |
| L169 | `AspisWithdrawFee27` | `fund-v3` | kind 3 | drop `poolThenSomeUsize24` |
| L170 | `AspisPoolHashTerminalCodec4` | `sound-only` | kind 2 | proof-body / caller update for pin-next |
| L170 | `AspisPoolHashWithdrawalValues4` | `sound-only` | kind 2 | proof-body / caller update for pin-next |
| L170 | `AspisWithdrawSource24` | `fund-v3` | kind 3 | drop `poolThenSomeUsize24` |
| L171 | `AspisGenesisSysWhole40` | `fund-v3` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2` |
| L171 | `AspisPoolHashWithdrawBundle4` | `sound-only` | kind 3 | drop `poolSliceArrayNe` |
| L171 | `AspisRolloverWhole40` | `fund-v3` | kind 2 | `five_premises_from_fixed14` `.2.2.2.2` -> `.2` |
| L171 | `AspisWithdrawValues24` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L172 | `AspisWithdrawCoherentWitness25` | `sound-only` | kind 2, kind 3 | drop `poolOptionU64Eq18`; update `Fixed10` projection |
| L173 | `AspisWithdrawAdmission24` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L173 | `AspisWithdrawReceipts24` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L174 | `AspisWithdrawEndpoints24` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L174 | `AspisWithdrawFrames24` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L174 | `AspisWithdrawNested24` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L174 | `AspisWithdrawRegisteredKey24` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L174 | `AspisWithdrawRegistryV2_25` | `sound-only` | kind 3 | drop `poolResultOk` |
| L174 | `AspisWithdrawScope24` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L174 | `AspisWithdrawTokenEffects24` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L175 | `AspisV2Codec35` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; `compare_self3` -> `full_slice2, slice_ne_self2` |
| L175 | `AspisWithdrawPhysical24` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L175 | `AspisWithdrawRegistered25` | `sound-only` | kind 3 | drop `poolResultOk` |
| L176 | `AspisWithdrawLayer1Statement24` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L177 | `AspisV2Master36` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; `compare_self3` -> `full_slice2, slice_ne_self2` |
| L177 | `AspisWithdrawLayer1Statement25` | `sound-only` | kind 2, kind 3 | drop `poolThenSomeUsize24`; update `Fixed10` projection |
| L177 | `AspisWithdrawLayer2Plug24` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L178 | `AspisV2EntryDecode35` | `sound-only` | kind 2, kind 3 | drop `poolSliceArrayNe`; `compare_self3` -> `full_slice2, slice_ne_self2` |
| L178 | `AspisWithdrawJointWitness25` | `sound-only` | kind 3 | drop `poolThenSomeUsize24`; drop `poolOptionU64Eq18`; drop `OptionTry26` |
| L178 | `AspisWithdrawLayer2Plug25` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L179 | `AspisAllKinds41` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L179 | `AspisV2Auth35` | `sound-only` | kind 2, kind 3 | drop `poolIsOkAnd`; drop `poolResultOk`; drop `Option.as_ref`; update `Fixed10` projection |
| L180 | `AspisFeeToken32` | `fund-v3` | kind 2, kind 3 | drop `poolIsOkAnd`; update `Fixed10` projection |
| L181 | `AspisFeeL1Values30` | `fund-v3` | kind 3 | drop `poolThenSomeUsize24` |
| L181 | `AspisFeeSettle32` | `fund-v3` | kind 2 | update `Fixed10` projection |
| L181 | `AspisTxWithdraw42` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L181 | `AspisV2Dispatch36` | `sound-only` | kind 3 | drop `Option.as_ref` |
| L182 | `AspisFeeL1Fields30` | `fund-v3` | kind 3 | drop `poolThenSomeUsize24` |
| L182 | `AspisFeePrepare32` | `fund-v3` | kind 3 | drop `ObsThen32` |
| L182 | `AspisTxWithdrawV1_42` | `sound-only` | kind 3 | drop `poolThenSomeUsize24`; drop `poolOptionU64Eq18`; drop `OptionTry26` |
| L182 | `AspisV2Load37` | `sound-only` | kind 2, kind 3 | drop `poolIsOkAnd`; update `Fixed10` projection |
| L183 | `AspisV2Prefix37` | `fund-v3` | kind 2, kind 3 | drop `poolIsOkAnd`; update `Fixed10` projection; update `ObsLayout` projection |
| L184 | `AspisFeeL1Admission30` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L185 | `AspisFeeL1Physical30` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L186 | `AspisFeeL1Statement30` | `fund-v3` | kind 2, kind 3 | drop `poolThenSomeUsize24`; update `Fixed10` projection |
| L186 | `AspisV2Complete37` | `fund-v3` | kind 2 | update `Fixed10` projection; update `ObsPrepare` projection |
| L187 | `AspisFeeL2Plug30` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L187 | `AspisKeepKinds45` | `sound-only` | kind 2 | proof-body / caller update for pin-next |
| L187 | `AspisV2Witness37` | `sound-only` | kind 2, kind 3 | drop `poolThenSomeUsize24`; drop `poolOptionU64Eq18`; drop `OptionTry26`; update `Fixed10` projection |
| L188 | `AspisFeeAllKinds31` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L188 | `AspisTagTwelve47` | `sound-only` | kind 2 | proof-body / caller update for pin-next |
| L188 | `AspisTxWithdrawV2_42` | `sound-only` | kind 3 | drop `poolThenSomeUsize24`; drop `poolOptionU64Eq18`; drop `OptionTry26` |
| L190 | `AspisFeePrefix32` | `fund-v3` | kind 2, kind 3 | drop `ObsThen32`; update `ObsLayout` projection |
| L192 | `AspisFeeComplete32` | `fund-v3` | kind 2 | update `ObsPrepare` projection |
| L193 | `AspisWeak24_49` | `fund-v3` | kind 3 | drop `poolThenSomeUsize24` |
| L194 | `AspisFeeCoherentGoal32` | `sound-only` | kind 3 | drop `poolOptionU64Eq18` |
| L194 | `AspisFeeWeak49` | `fund-v3` | kind 3 | drop `poolThenSomeUsize24` |
| L195 | `AspisFeeCoherent32` | `sound-only` | kind 2, kind 3 | drop `poolOptionU64Eq18`; update `Fixed10` projection |
| L195 | `AspisTx49` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |
| L196 | `AspisFeeSatisfierGoal32` | `sound-only` | kind 3 | drop `poolThenSomeUsize24`; drop `poolOptionU64Eq18`; drop `OptionTry26` |
| L197 | `AspisFeeSatisfier32` | `sound-only` | kind 3 | drop `poolThenSomeUsize24`; drop `poolOptionU64Eq18`; drop `OptionTry26` |
| L198 | `AspisFeeRelayerSatisfier32` | `sound-only` | kind 3 | drop `poolThenSomeUsize24`; drop `poolOptionU64Eq18`; drop `OptionTry26` |
| L199 | `AspisFeeSeq58` | `sound-only` | kind 3 | drop `poolThenSomeUsize24` |

## 9. Receipts and Resource Summary

Executed on `BUILD_USER@BUILD_HOST` under `tools/pinrep/lane_run.py` (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-M7000`, `jobs=3`, `>= 16 GiB` free RAM gate, `HOLD` checked before every wave):

| Metric | Value |
| --- | --- |
| Total unique modules compiled GREEN in `gm-pnjoint` | `1,248 / 1,248` (`880` Round 1 + `368` Resume Round) |
| Failed / OOM / cap-killed | `0` |
| Max wall time (single module) | `101.73s` (`poolhash3cert/External21.lean`) |
| Total CPU wall time (sum of 1,248 modules) | `9,131.1s` |
| Max peak RSS | `7,034,664 KiB` (`6.71 GiB`, `AspisRefusalGuard3CloseG36.lean`) |
| Max swap | `0 KiB` |
| Free disk on `OFFLOADS` at final seal | `80 GiB` (`>= 66 GiB` floor) |
| Final sealed object count | `9,995` `.olean` files |
| Final sealed `OFFLOADS/pn-joint-20261208/objects/SHA256SUMS` sha256 | `c038843ec94e1403f5ff830c08d03de5842be6ff69470b695b9a715c94e42158` |

## 10. Stopped Edges

**None (`0`).** Every in-scope module (`sound-only`, `shared` under `proofs/soundness/`, `fund-v3`, in-scope `completeness`, and `redirect-page-function`) is GREEN and sealed.

## 11. What Was Not Done

- Did **not** touch `RuntimeFaithful31` or double-spend (`codex/ds-inv-20261208`).
- Did **not** compile the `31` privacy-lane completeness modules waiting on `AspisBlitzRustConvW5Campaign` (out of scope per `pnjoint.PRIV-GO`; ready for the privacy lead to compile on top of this sealed root).
- Did **not** restore any of the `12` dropped contract modules.
- Did **not** push to `origin` (pushed only to `archive/wip/sound/pn-joint`).
- Did **not** write into any source root or another job's folder.

FINAL SEAL: `OFFLOADS/pn-joint-20261208/objects/SHA256SUMS` sha256 `c038843ec94e1403f5ff830c08d03de5842be6ff69470b695b9a715c94e42158`; repair tip `93671802360` (`codex/pn-joint-20261208`, pushed to `archive/wip/sound/pn-joint`).
