# Completeness Link and Verifier Bridge (`proofs/completeness/real-prover-link/`)

**Status: REDUCED, not established.** None of the modules in this directory is a release headline.

This directory carries the privacy lane's completeness-link and cross-emission verifier-bridge modules ported onto the unified release tree and the new pin-step `ProverAspis` default emission (`build/proofs/selection/SELECTION-PINSTEP-CHANGES.tsv`, compiled objects in `OFFLOADS/codex-pv-cpport-20261207/objects`, overlay table `build/proofs/selection/SELECTION-COMPLETENESS-LINK.tsv`).

## Recheck against the G39 zero-padded folded tree

13 of the 95 modules import a module G39 changed (list and reason in `G39-AFFECTED.tsv`). All 13 compile unchanged against the G39 objects, in the root `OFFLOADS/codex-pv-cpg39-20261207/objects`; the environment check and the axiom audit are in `CPG39-RESULT.md`. No module here names `HonestWordPacking.folded`. The alignment of the third tree on all 2^18 zero-padded leaves is not proved by this directory.

## Second and third port: alignment modules written after the first port (125 modules now)

The directory holds 125 modules: the 95 of the first port, 22 added by the second port, 5 by the third, 2 by the fourth (`CpAlignFinalHelpers`, `CpAlignFinalComposed`, from archive commit 689d4f836ee) and `CpAlignFinalAdopted`, written here (restatements of the four composed theorems with `ContractOpt` and two prover-side rows derived). Twenty-one are alignment modules (`CpAlignSemMask`, `SemInterp`, `SemRounds`, `CircleRows`, `OpeningFold`, `ZeroPadAccept`, `TranscriptSeq`, `TerminalBridge`, the `ModelSem*` and `ModelOpen*` and `ModelBytes` modules, and the three `Stage24*` modules) that the alignment worker wrote after the first port, in the old environment; they are carried from archive commit bd8b060fd08 and recompiled against the new translation. The 22nd, `CpAlignFoldedPadEq`, was written here: it proves that the source's `foldedZeroPad` is the tree's `foldedPadded`. On the way in, the two hypotheses `optU32` and `andT` (or `andW`), whose library statements no longer exist in the new translation, were removed from four theorems (`compile_transfer_publicPre_and_consistent`, `compile_withdrawal_publicPre_and_consistent`, `stage24_client_self_verify_ok_transfer`, `stage24_client_self_verify_ok_withdrawal`); one argument inside `explicit_accept_ks23_zeroPad` was changed from `folded` to `foldedPadded` to match the tree; and file-wide heartbeat and recursion limits were replaced by limits on single declarations (the 14 earlier CpAlign files were treated the same way in a follow-up). The alignment is NOT finished: the last stage and the final assembly are still in work, and completeness is not closed. Third step: the five files of the last stage (`CpAlignStage24Weights`, `Query`, `Vecs`, `Core` and `CpAlignStage24`, from archive commit 066be3a8546) are ported, with the same two hypotheses removed from `stage24_pack_and_verify_transfer` and `_withdrawal`; the final wiring into the composed completeness theorem is still in work, and completeness is not closed. Records: `docs/completeness/CPPORT2-RESULT.md`.

## The composed theorem and what it still takes

Status stays "REDUCED, not established". The composed completeness theorem no longer has an alignment hypothesis: `CpAlign.emitted_freshWallet_complete_and_x1_verifies_transfer` (`CpAlignFinalComposed.lean`; the withdrawal and `prove_for_publication` forms are alongside; the restatements `..._adopted` in `CpAlignFinalAdopted.lean` drop four hypotheses that existing lemmas derive from others) is stated for a first call from a fresh wallet with no `ModelCoreAlign` or similar premise. What it still takes is classified hypothesis by hypothesis in `docs/completeness/COMPLETENESS-ROWS.md`, part two: library rows that the owner adopted (29, including the three adopted on 8 December 2026); allocation-success assumptions (12); one source fact outside the translation, `hwallet` (the wallet constructor only accepts payments whose commitment limb 7 is non-zero); scope and execution premises and data binders (19, including `hEnv`, the fresh-wallet environment); `DigestAgree` (two implementations of one digest function, in the conclusion); and 13 hypotheses that are on no adopted list, among them `hAny` (the two `Iterator.any.default` constants of the two packages, not provable), `PAUnwrapOrElse` (broader than the adopted row) and the array-map and reserve rows that are derivable from adopted rows but are stated here in their old form. The `prove_for_publication` form also takes `HostCoreAttemptAgree`, which is neither proved nor adopted. The landing lead decides the status word.

## What each group proves and assumes

1. **Group 1 — `CpLink*` (33 modules) plus `AspisRefusalTransport*` (5 support modules)**
   - **Proves**: Connects the emitted retrying core prover (`ProverAspis.prover.prove_masked_retrying_from_timed_with_digest`) through the refusal-transport law (`AspisRefusalTransportFinal`) and the G36 refusal bound (`AspisRefusalFinalG36`) to show that on the first call of a fresh wallet, the core prover fails to publish only on `.exhausted`, with exhaustion probability at most `eightAttemptG36Exact (7 * 3552902) <= 33 / 10000` (`CpLinkComposedG36`, `CpLinkG37bBridge`). Also proves `CpLinkG37bBridge` linking G37/G38 compiled payments to G32 `completeness_wallet_full` (including withdrawal blocks 27–29 zero-kind equality), `CpLinkPackFull` (`one_tx::pack` functional correctness given preconditions), and `CpLinkSafety` / `CpLinkSafetyX1V3` (publication safety modulo `hTerminal`, closed in Group 2).
   - **Assumes**: Adopted Rust stdlib/zeroize/digest library rows, heap allocation hypotheses (including `reserve72 : I2.StdVecTryReserveExactRows72Success`), nonce-store contract `hres_agree`, payment compilation + wallet sentinel `hwallet` (`recipient_commitment[7] != 0` transfer / `change_commitment[7] != 0` withdrawal), `htg`, and (in `CpLink*` before `CpAlign*`) `hPrecheck` and `hNoTerm`.

2. **Group 2 — `CpVerif*` (16 modules) and `CpRows*` (6 modules)**
   - **Proves**: Closes `hTerminal` (`CpVerifTerminal.pa_terminal_qm31_eq_x1`: native `ProverAspis` `*_literal` terminal equals SBF `AspisX1` `*_factored`/`*_windowed`/`*_mask_basis` terminal on the verifier domain), proves bidirectional equivalence `ProverAspis...verify_unobserved <-> AspisX1...verify_unobserved` across all 10 stages (`CpVerifMain`), derives safety (`prove_for_publication` returning `Ok(published)` implies the 55,815-byte body is accepted by `AspisX1...verify_unobserved`) and the liveness half (`ModelAccepts` implies client self-verification `ProverAspis...verify_unobserved` accepts), and restates all of them in `CpRowsMain` using adopted rows only (`docs/completeness/COMPLETENESS-ROWS.md`; the three rows `PASliceArrayNe`, `PAIteratorAnyChunksExactU8`, and `X1OptionEqU64` were adopted by the owner as written on 7 December 2026). `CpRowsDigest` reduces `DigestAgree HostSha256 (dig H) () ()` to `HostHashvIsOracle H`.
   - **Assumes**: 16 adopted library rows (7 prover owner-list rows, 6 verifier trust-map rows, 3 adopted by the owner on 7 December 2026), allocation hypotheses (`hSmall*`, `hBuf*`, `hBox*`, `hAlloc`, `hBox`), `hd : DigestAgree` (two implementations of SHA-256: `HostSha256` vs `SolanaDigest` / `dig H`), and on the liveness half the 6 model premises (`hpre`, `hcons`, `himg`, `hnbad`, `hncoinc`, `hmodel`).

3. **Group 3 — `CpTrace*` (6 modules) plus `AspisTraceLink*` (15 repaired support modules)**
   - **Proves**: Exact cell-for-cell equality of all `16 x 1024 = 16,384` base-trace cells between emitted `compiled.semantic_c1.c1` and G32 `NonVacuityW12.honestTrace` for both transfer and withdrawal (`CpTraceBlocks`, now with zero library-row hypotheses after dropping `optU32`, `andT`/`andW`, `mapRow`, `hrc`, `hric`); discharges `one_tx::pack` shape/length/capacity/slot preconditions (`CpTracePack`); constructs oracle-derived `slicerOfRun` / `msOfRun` (`CpTraceCoins`); and composes them in `CpTraceComposed`.
   - **Assumes**: `CpTraceBlocks` assumes only compilation success `h` and `WalletHonest20` (`hwh`). `CpTraceComposed` assumes the Group 1 hypotheses plus pack stdlib/digest rows (`hDigTotal`, `hPairNe`, `hSort`, `hDedup`), and its pack/accepts clause quantifies over `pw : PublishedPackWitness` (which carries `CoreAndStageDAlign`, `hnotRef`, `hpub`, `hvecs`, `hq_eq`, and canonical bounds — **ASSUMED, not proved**).

4. **Group 4 — `CpAlign*` (14 compiled modules; 5 uncompiled drafts left out)**
   - **Proves**: Discharges `hPrecheck` unconditionally (`CpAlignPrecheck`) and classifies all 11 `Terminal21` constructors (`CpAlignNoTerm`: 8 Aspis/arithmetic/allocation tags impossible; 3 environment/randomness tags `.entropyOS`, `.entropyZero`, `.reservation` genuinely reachable and discharged under `FreshCallEnvOk`, or listed in the conclusion of `honestCall21_outcome_unconditional`). Constructs `runOf`, `k`, `modelPub`, `nodeVal`, `HonestCompactPub`, Checks 1–2 (`¬ RefusedMaskSampler`, `¬ RefusedDSampler`), salts, and header `wire_prefix_magic`/`wire_len` directly from `EmittedCallPublished` and G32 `Accepts` (`CpAlignEmittedBase`, `CpAlignEmittedRun`, `CpAlignHeader`, `CpAlignPreludeCoins`, `CpAlignComposed`). Also carries the compiled stages 5–7 and 9–11 (`CpAlignSlicerPVSim`, `CpAlignC1Encode`, `CpAlignHelperC2`: masked columns, C1 480-B leaf, root `r0`, helper `h1` and Check 3 pole test, C2 128-B leaf, root `r1`). The five uncompiled draft modules (`CpAlignSemMask`, `CpAlignSemRounds`, `CpAlignCircleRows`, `CpAlignOpeningFold`, `CpAlignZeroPadAccept`) are left out of the tree.
   - **Assumes**: Everything in Group 3 except `hPrecheck`, `hNoTerm`, and the constructed prelude/header fields of `PublishedPackWitness`; adds the environment hypothesis `hEnv : FreshCallEnvOk c pc` (omitted in `honestCall21_outcome_unconditional`); and leaves **ASSUMED, not proved** inside the conclusion of `emitted_freshWallet_complete_and_g32_accepts_*_aligned` both `ModelCoreAlign` and `VerifBridgeInputs` (see below).

## What completeness still assumes (alignment is not finished)

End-to-end completeness of the real emitted prover against the on-chain verifier is **REDUCED, not established**. The remaining unproved Aspis-code / cross-model gaps are carried explicitly by these hypotheses:

- **`ModelCoreAlign`** (inside `CpAlign.emitted_freshWallet_complete_and_g32_accepts_transfer_aligned` and `_withdrawal_aligned`): assumes `¬ attemptRefusedFull` Checks 3–11 and byte equality of the compact front/openings (`front_openings_eq`, bytes `8..28,359`) and three merged multiproof slots (`merged_slots_eq`, bytes `28,359..55,431`) between PVSim and G32 `wAttemptFull`. Stages 5–7 and 9–11 are proved in `CpAlignSlicerPVSim`/`CpAlignC1Encode`/`CpAlignHelperC2`, but stages 8, 13–19 (sumcheck `maskSum`/rounds, Check 4, circle rows 25–26 and Check 7, opening folds 27–30, folded leaf encoding, and wiring `r0`/`r1`/`r2`) are not yet closed. In addition, an uncompiled draft noted that Rust/PVSim zero-pad folded leaves at indices `>= 65536` while G32 `HonestWordPacking.folded` wraps modulo `2^18`, so full closure must target the zero-padded G32 variant.
- **`VerifBridgeInputs`** (inside `CpAlign.emitted_freshWallet_complete_and_g32_accepts_*_aligned`): assumes `hvecs` (`verifier.candidate.one_tx.final_sumcheck_vectors = ok (.Ok ...)`), `hq_eq`, canonical bounds (`hclaim_c`, `hrhs2_c`, `hq_len`, `hf_c`, `hrel_c`, `hq_c`), and `cert_eq` (the 384-byte Stage-D certificate equals `inp.stored.drop 55431`). `CpVerifTerminal` closes `hTerminal`, but wiring it into `final_sumcheck_vectors` and Stage-D `cert_eq` is not done.
- **`PublishedPackWitness` / `CoreAndStageDAlign`** (inside `CpTrace.emitted_freshWallet_complete_and_g32_accepts_transfer` and `_withdrawal`): the unaligned predecessor of `ModelCoreAlign` + `VerifBridgeInputs` that also assumes `hnotRef`, `hpub`, `wire_prefix_magic`, and `wire_len`.
- **`hPrecheck` and `hNoTerm`** (on `CpLinkComposedG36`, `CpLinkG37bBridge`, and `CpTraceComposed`): assumed on those theorems, discharged in `CpAlign` (with `hNoTerm` discharged under `hEnv : FreshCallEnvOk c pc`).
- **`hwallet`** (on `CpLinkG37bBridge`, `CpTraceComposed`, `CpAlignComposed`): unemitted wallet sentinel check (`recipient_commitment[7] != 0` for transfer, `change_commitment[7] != 0` for withdrawal).
- **`hd : DigestAgree`** (on `CpVerifMain` and `CpRowsMain`): equates the client's `HostSha256` (`aspis_prover.host_hashv`, `sha2` crate) with `AspisX1.SolanaDigest` / `AspisRefine.dig H` (`CpRowsDigest` reduces it to `HostHashvIsOracle H`).
- **Environment, allocation, and library rows**: OS entropy availability and nonce uniqueness (`hEnv`), nonce-store contract (`hres_agree`), heap allocations (`reserve72`, `hAlloc57`, `halloc`, `havail8`, `haw`, `hae`, `hSmall*`, `hBuf*`, `hBox*`, `hAlloc`, `hBox`), opaque `platform : I1.PlatformWord64` (never unfolded), and adopted Rust stdlib/zeroize/digest rows.

## Hypotheses dropped in the pin-step port

Compared with the pre-pin-step sources on `replay-pin3-20261202`, the following dropped pin-step premises (`docs/privacy/PREMISES-TO-DROP.tsv`) were removed all the way up:
- From `CpLinkRefusalEmitted`, `CpLinkComposed`, `CpLinkComposedFinal`, `CpLinkComposedG36`, `CpLinkG37bBridge`, `CpTraceComposed`, `CpAlignComposed`: `rangeRow`, `mapId`, `contents`, `asSliceQM31`, `hopt32`, `andT`, `andW`, `asSliceM31`, `tfRow`, `has_slice`, `optEq`, `hopt_as_ref` (12 hypotheses removed); `reserve72` kept its name with new type `I2.StdVecTryReserveExactRows72Success`.
- From `CpLinkG37bBridge` (`emitted_rust_writer_chain_withdrawal_zero_kind`, `g37b_*_meets_g32_completeness`): `rangeRow`, `optU32`, `andT`/`andW`, `mapRow` removed.
- From `AspisTraceLinkBanks`, `AspisTraceLinkMergeCols`, `AspisTraceLinkParts`, `AspisTraceLinkCompile`, `CpTracePoseidon`, `CpTraceAuxPath`, `CpTraceBlocks`, `CpTraceComposed`, `CpAlignComposed`: `hrc` (`ContractRangeContains`), `hric` (`ContractRangeInclusiveContains`), `optU32`, `andT`/`andW`, `mapRow` removed (`CpTraceBlocks` now has 0 library-row hypotheses).
- From `CpAlignNoTerm` and `CpAlignComposed.honestCall21_outcome_unconditional`: `rangeRow`, `mapId`, `hopt32`, `andT`, `andW` removed; `contents : I2.StdVecReserveContents` retyped to `reserve : I2.StdVecTryReserveExactContents`.

## Exact hypotheses of quoted theorems after the port (generated by script)

Generated directly from source by `python3 tools/cpport/extract_quoted_hyps.py --markdown`:

### `CpLink.emitted_retrying_freshWallet_complete_g36_of_rows` (`CpLinkComposedG36.lean`)
*First-call bound (core)* — **39 explicit hypotheses** (7 data/type binders omitted):
- **adopted library row** (28): `platform`, `mapRow`, `contents_exact`, `hco`, `htz`, `hrange`, `hpair`, `sortTotal`, `sortAdopted`, `dedupTotal`, `dedupAdopted`, `intoIter`, `mt1`, `mt2`, `mt3`, `zRow`, `hrev`, `htry_arr`, `hmap`, `hclone`, `hopt64`, `hunwrap`, `guard2`, `hmapQ`, `hRevSpec`, `row32`, `row64`, `hasref32`
- **allocation** (6): `reserve72`, `hAlloc57`, `halloc`, `havail8`, `haw`, `hae`
- **environment** (1): `hres_agree`
- **model premise** (2): `returned`, `htg`
- **Aspis fact still assumed** (2): `hPrecheck`, `hNoTerm`

### `CpLink.emitted_retrying_freshWallet_complete_g36_g37b_transfer` (`CpLinkG37bBridge.lean`)
*First-call bound + G37b/G32 (transfer)* — **44 explicit hypotheses** (15 data/type binders omitted):
- **adopted library row** (31): `platform`, `mapRow`, `contents_exact`, `hco`, `htz`, `hrange`, `hpair`, `sortTotal`, `sortAdopted`, `dedupTotal`, `dedupAdopted`, `intoIter`, `mt1`, `mt2`, `mt3`, `zRow`, `hrev`, `htry_arr`, `hmap`, `hclone`, `hopt64`, `hunwrap`, `guard2`, `hmapQ`, `hRevSpec`, `row32`, `row64`, `hasref32`, `ContractMap`, `ContractClone`, `ContractOpt`
- **allocation** (6): `reserve72`, `hAlloc57`, `halloc`, `havail8`, `haw`, `hae`
- **environment** (1): `hres_agree`
- **model premise** (3): `hpay`, `hcompile`, `htg`
- **Aspis fact still assumed** (3): `hwallet`, `hPrecheck`, `hNoTerm`

### `CpLink.emitted_retrying_freshWallet_complete_g36_g37b_withdrawal` (`CpLinkG37bBridge.lean`)
*First-call bound + G37b/G32 (withdrawal)* — **44 explicit hypotheses** (15 data/type binders omitted):
- **adopted library row** (31): `platform`, `mapRow`, `contents_exact`, `hco`, `htz`, `hrange`, `hpair`, `sortTotal`, `sortAdopted`, `dedupTotal`, `dedupAdopted`, `intoIter`, `mt1`, `mt2`, `mt3`, `zRow`, `hrev`, `htry_arr`, `hmap`, `hclone`, `hopt64`, `hunwrap`, `guard2`, `hmapQ`, `hRevSpec`, `row32`, `row64`, `hasref32`, `ContractMap`, `ContractClone`, `ContractOpt`
- **allocation** (6): `reserve72`, `hAlloc57`, `halloc`, `havail8`, `haw`, `hae`
- **environment** (1): `hres_agree`
- **model premise** (3): `hpay`, `hcompile`, `htg`
- **Aspis fact still assumed** (3): `hwallet`, `hPrecheck`, `hNoTerm`

### `CpRows.prove_for_publication_ok_implies_x1_verified_adopted` (`CpRowsMain.lean`)
*Safety (adopted rows)* — **21 explicit hypotheses** (16 data/type binders omitted):
- **adopted library row** (16): `hco`, `htz`, `hNePA`, `hNeX1`, `hAnyPA`, `hAnyX1`, `hResPA`, `hResX1`, `hUnwrapPA`, `hUnwrapX1`, `hMapPA`, `hClonePA`, `hMapX1`, `hCloneX1`, `hOptEqPA`, `hOptEqX1`
- **allocation** (3): `hSmallX1`, `hBufX1`, `hBoxX1`
- **two implementations of one function** (1): `hd`
- **model premise** (1): `hok`

### `CpRows.model_accepted_implies_client_self_verify_ok_adopted` (`CpRowsMain.lean`)
*Liveness half — client self-verify (adopted rows)* — **29 explicit hypotheses** (7 data/type binders omitted):
- **adopted library row** (16): `ContractNe`, `ContractMap`, `ContractAny`, `ContractUnwrap`, `ContractReserve`, `ContractClone`, `hco`, `htz`, `hNePA`, `hAnyPA`, `hResPA`, `hUnwrapPA`, `hMapPA`, `hClonePA`, `hOptEqPA`, `hOptEqX1`
- **allocation** (6): `hAlloc`, `hBox`, `hSmallPA`, `hSmallX1`, `hBufPA`, `hBoxPA`
- **two implementations of one function** (1): `hd`
- **model premise** (6): `hpre`, `hcons`, `himg`, `hnbad`, `hncoinc`, `hmodel`

### `CpRows.model_accepted_implies_pa_verify_unobserved_ok_adopted` (`CpRowsMain.lean`)
*Liveness half — general provider (adopted rows)* — **29 explicit hypotheses** (10 data/type binders omitted):
- **adopted library row** (16): `ContractNe`, `ContractMap`, `ContractAny`, `ContractUnwrap`, `ContractReserve`, `ContractClone`, `hco`, `htz`, `hNePA`, `hAnyPA`, `hResPA`, `hUnwrapPA`, `hMapPA`, `hClonePA`, `hOptEqPA`, `hOptEqX1`
- **allocation** (6): `hAlloc`, `hBox`, `hSmallPA`, `hSmallX1`, `hBufPA`, `hBoxPA`
- **two implementations of one function** (1): `hd`
- **model premise** (6): `hpre`, `hcons`, `himg`, `hnbad`, `hncoinc`, `hmodel`

### `CpRows.verify_unobserved_pa_iff_x1_adopted` (`CpRowsMain.lean`)
*Verifier equivalence (adopted rows)* — **23 explicit hypotheses** (8 data/type binders omitted):
- **adopted library row** (16): `hco`, `htz`, `hNePA`, `hNeX1`, `hAnyPA`, `hAnyX1`, `hResPA`, `hResX1`, `hUnwrapPA`, `hUnwrapX1`, `hMapPA`, `hClonePA`, `hMapX1`, `hCloneX1`, `hOptEqPA`, `hOptEqX1`
- **allocation** (6): `hSmallPA`, `hSmallX1`, `hBufPA`, `hBufX1`, `hBoxPA`, `hBoxX1`
- **two implementations of one function** (1): `hd`

### `CpTrace.compiled_c1_eq_honestTrace_transfer` (`CpTraceBlocks.lean`)
*Trace equality 16x1024 (transfer)* — **2 explicit hypotheses** (5 data/type binders omitted):
- **model premise** (2): `h`, `hwh`

### `CpTrace.compiled_c1_eq_honestTrace_withdrawal` (`CpTraceBlocks.lean`)
*Trace equality 16x1024 (withdrawal)* — **2 explicit hypotheses** (5 data/type binders omitted):
- **model premise** (2): `h`, `hwh`

### `CpTrace.emitted_freshWallet_complete_and_g32_accepts_transfer` (`CpTraceComposed.lean`)
*Composed with PublishedPackWitness (transfer)* — **48 explicit hypotheses** (15 data/type binders omitted):
- **adopted library row** (35): `hDigTotal`, `hPairNe`, `hSort`, `hDedup`, `platform`, `mapRow`, `contents_exact`, `hco`, `htz`, `hrange`, `hpair`, `sortTotal`, `sortAdopted`, `dedupTotal`, `dedupAdopted`, `intoIter`, `mt1`, `mt2`, `mt3`, `zRow`, `hrev`, `htry_arr`, `hmap`, `hclone`, `hopt64`, `hunwrap`, `guard2`, `hmapQ`, `hRevSpec`, `row32`, `row64`, `hasref32`, `ContractMap`, `ContractClone`, `ContractOpt`
- **allocation** (6): `reserve72`, `hAlloc57`, `halloc`, `havail8`, `haw`, `hae`
- **environment** (1): `hres_agree`
- **model premise** (3): `hpay`, `hcompile`, `htg`
- **Aspis fact still assumed** (3): `hwallet`, `hPrecheck`, `hNoTerm`
- **Aspis fact still assumed (inside conclusion)**: Pack/accepts clause in the conclusion quantifies over `pw : PublishedPackWitness` (carries `hnotRef`, `hpub`, `hvecs`, `hq_eq`, canonical bounds, and `CoreAndStageDAlign` — ASSUMED, not proved).

### `CpTrace.emitted_freshWallet_complete_and_g32_accepts_withdrawal` (`CpTraceComposed.lean`)
*Composed with PublishedPackWitness (withdrawal)* — **48 explicit hypotheses** (15 data/type binders omitted):
- **adopted library row** (35): `hDigTotal`, `hPairNe`, `hSort`, `hDedup`, `platform`, `mapRow`, `contents_exact`, `hco`, `htz`, `hrange`, `hpair`, `sortTotal`, `sortAdopted`, `dedupTotal`, `dedupAdopted`, `intoIter`, `mt1`, `mt2`, `mt3`, `zRow`, `hrev`, `htry_arr`, `hmap`, `hclone`, `hopt64`, `hunwrap`, `guard2`, `hmapQ`, `hRevSpec`, `row32`, `row64`, `hasref32`, `ContractMap`, `ContractClone`, `ContractOpt`
- **allocation** (6): `reserve72`, `hAlloc57`, `halloc`, `havail8`, `haw`, `hae`
- **environment** (1): `hres_agree`
- **model premise** (3): `hpay`, `hcompile`, `htg`
- **Aspis fact still assumed** (3): `hwallet`, `hPrecheck`, `hNoTerm`
- **Aspis fact still assumed (inside conclusion)**: Pack/accepts clause in the conclusion quantifies over `pw : PublishedPackWitness` (carries `hnotRef`, `hpub`, `hvecs`, `hq_eq`, canonical bounds, and `CoreAndStageDAlign` — ASSUMED, not proved).

### `CpAlign.emitted_freshWallet_complete_and_g32_accepts_transfer_aligned` (`CpAlignComposed.lean`)
*Composed aligned (transfer)* — **47 explicit hypotheses** (15 data/type binders omitted):
- **adopted library row** (35): `hDigTotal`, `hPairNe`, `hSort`, `hDedup`, `platform`, `mapRow`, `contents_exact`, `hco`, `htz`, `hrange`, `hpair`, `sortTotal`, `sortAdopted`, `dedupTotal`, `dedupAdopted`, `intoIter`, `mt1`, `mt2`, `mt3`, `zRow`, `hrev`, `htry_arr`, `hmap`, `hclone`, `hopt64`, `hunwrap`, `guard2`, `hmapQ`, `hRevSpec`, `row32`, `row64`, `hasref32`, `ContractMap`, `ContractClone`, `ContractOpt`
- **allocation** (6): `reserve72`, `hAlloc57`, `halloc`, `havail8`, `haw`, `hae`
- **environment** (2): `hres_agree`, `hEnv`
- **model premise** (3): `hpay`, `hcompile`, `htg`
- **Aspis fact still assumed** (1): `hwallet`
- **Aspis fact still assumed (inside conclusion)**: Pack/accepts clause in the conclusion is conditional on `ModelCoreAlign` (Checks 3-11 + `front_openings_eq` + `merged_slots_eq`, 10 open PVSim-vs-G32 arithmetic/encoding stages — ASSUMED, not proved) and `VerifBridgeInputs` (`hvecs`, `hq_eq`, canonical bounds, `cert_eq` — ASSUMED, not proved).

### `CpAlign.emitted_freshWallet_complete_and_g32_accepts_withdrawal_aligned` (`CpAlignComposed.lean`)
*Composed aligned (withdrawal)* — **47 explicit hypotheses** (15 data/type binders omitted):
- **adopted library row** (35): `hDigTotal`, `hPairNe`, `hSort`, `hDedup`, `platform`, `mapRow`, `contents_exact`, `hco`, `htz`, `hrange`, `hpair`, `sortTotal`, `sortAdopted`, `dedupTotal`, `dedupAdopted`, `intoIter`, `mt1`, `mt2`, `mt3`, `zRow`, `hrev`, `htry_arr`, `hmap`, `hclone`, `hopt64`, `hunwrap`, `guard2`, `hmapQ`, `hRevSpec`, `row32`, `row64`, `hasref32`, `ContractMap`, `ContractClone`, `ContractOpt`
- **allocation** (6): `reserve72`, `hAlloc57`, `halloc`, `havail8`, `haw`, `hae`
- **environment** (2): `hres_agree`, `hEnv`
- **model premise** (3): `hpay`, `hcompile`, `htg`
- **Aspis fact still assumed** (1): `hwallet`
- **Aspis fact still assumed (inside conclusion)**: Pack/accepts clause in the conclusion is conditional on `ModelCoreAlign` (Checks 3-11 + `front_openings_eq` + `merged_slots_eq`, 10 open PVSim-vs-G32 arithmetic/encoding stages — ASSUMED, not proved) and `VerifBridgeInputs` (`hvecs`, `hq_eq`, canonical bounds, `cert_eq` — ASSUMED, not proved).

### `CpAlign.honestCall21_outcome_unconditional` (`CpAlignComposed.lean`)
*Unconditional outcome classification* — **6 explicit hypotheses** (3 data/type binders omitted):
- **adopted library row** (3): `platform`, `reserve`, `htz`
- **allocation** (2): `haw`, `hae`
- **model premise** (1): `returned`


