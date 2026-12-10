TARGET: release on main 61abe449c8f (selection build/proofs/selection/SELECTION-RELEASE-20261208.tsv, 9,881 modules, one environment); prover translation = QUICK only (ProverAspis/Funs.lean sha256 3faf85e66b9e151edba0967aea2b6b3afe1cfb3b711765b4832b986d3543703e); verifier translation AspisX1, pool translation AspisX2 as selected there.

# End-to-End Security Theorem for a Real Payment: Scope and Gap Analysis

## Governing Security Contract

Two contract documents exist in the repository:

1. `history/research/100bit-spend-path-20261013/design/SECURITY-CONTRACT-20261021.md` (October 2026, two-transaction design; explicitly marked superseded by its header note).
2. `history/research/future-version/ONE-TRANSACTION-GAME.md` (11 November 2026): on `main` (`61abe449c8f`), this file ends at **§12.12** (1–2 December 2026). **Section 12.13** ("What the proved redirect theorems cover, sentence by sentence", Audit 27, 3 December 2026, commit `17e49bd6831`) exists on the archive branches `aspis/rr-rehome-20261207` and `aspis/rr-audit4-20261208` (`docs/research/future-version/ONE-TRANSACTION-GAME.md:1949-2016`), and is **NOT on `main`**. Alongside it stand the owner's accounting rulings in `history/research/future-version/OWNER-DECISIONS-20261118.md` items **34 and 35** (25 November 2026; identical on `main` and `aspis/rr-audit4-20261208`).

This analysis uses the **newest contract**: `ONE-TRANSACTION-GAME.md` §§1, 1.2a, 11, 12 **through §12.13** (noting explicitly that §12.13 is on `archive` `aspis/rr-audit4-20261208`, not on `main`), plus `OWNER-DECISIONS-20261118.md` items **34 and 35**:

- **Target**: 100-bit classical security in the random-oracle model for SHA-256, with no proof-of-work credit and no work-normalisation tricks.
- **D4 work metric (`ONE-TRANSACTION-GAME.md`, `OWNER-DECISIONS-20261118.md` §§34–35)**: Each adversary hash query (`Q` / `q`), each submitted proof (`k` / `submissions`, §35), each observed honest spend (`n` / `calls`, §34), and each attacker own-prove call (`p`) counts as 1 unit of work; failure/distinguishing probability must be at most `(work + submissions + calls + own_proves) / 2^100` (with any residual cryptographic assumption, such as Poseidon2 nullifier one-wayness adopted in §12.10, stated explicitly and never hidden).
- **Zero-query / single-attempt condition**: At `Q = 0` and 1 attempt/call, the bound must itself be `≤ 2^-100`.
- **Withdrawal binding (WD / PayoutBound, §1.2a form (B))**: An accepted withdrawal must pay exactly the statement's `amount` from the statement's pool vault to the statement's `destination_token_account` under the statement's `deployment_domain`, and a private transfer must make no destination payout.
- **Observable attempt count (§12.6)**: The prover's winning attempt count (1..8) and refusal (`⊥`) are observable.
- **Section 12.13 record (Audit 27, 3 December 2026 — NOT on `main`, record not amendment)**: Records W1–W7 without lowering any contract requirement: redirect resistance against the contract remains not established; W1 (attempt index observable, addressed in `AspisRRIdx*` / `AspisRRPageOut3*`), W2 (public data beside proof: owner keys, deposit opening, encrypted payloads), W3 (§12.10 Poseidon2 one-wayness assumption supersedes K4's "derived"), W4 (the redirect *event* mentions neither simulator; the witness term mentions auxiliary provider `RP_L`), W5 (`R0P.Public` binds fee, fee account, delivery digest, anchor sequence), W6 (limits of the proved redirect theorems: fixed/pre-drawn honest payments, model vs emitted prover, verifier-only verdict outside Pool/registry checks, opaque bottom reply, non-adaptive upload/faults, shared nonce store, non-failing allocation, disjoint wallet SHA-256, `Win_h` not `WinRR`), and W7 (wallet conformance gate K1–K3, K7, E1'', Q1 unproved).

---

## (a) Inventory of Existing Machine-Checked Headlines

All facts below are read directly from the Lean sources in `SELECTION-RELEASE-20261208.tsv` and the release audit outputs in `build/proofs/release-20261208/audits/out/`.

### 1. Rust Verifier Knowledge Soundness

- **Headline**: `AspisBlitzRustClean.rust_campaign_soundness_final` (`proofs/soundness/rust-verifier/src/AspisBlitzRustCleanFinal.lean:198-212`).
- **Companions**:
  - Model campaign soundness: `AspisRR.RoundKSC5.campaign_D4_final` (`proofs/soundness/verifier-and-pool/refine/AspisRRKSC5Final.lean:24-28`; 3 standard axioms only).
  - Extractor validity: `AspisR1.GSByteJointSpendExtractor.returned_valid` (`proofs/foundations/core/GSByteJointSpendExtractor.lean:32-41`) proving `extract pub W V coins = some w → AspisR1.SpendRelation.Rspend pub w`.
  - Non-vacuity: `AspisBlitzRustNV.rust_verifier_nonvacuous_real` (`proofs/soundness/verifier-and-pool/refine/AspisBlitzRustNV5Consistent.lean`; exhibits `c, H, input` with `RustAccepts c H input ∧ rustVerdict H c = true`).
- **Game / state machine**: Adaptive `k`-round oracle campaign (`AspisBlitzRustCampW2.Adversary Bytes State EntryContext := Log Bytes State → List (EntryContext × Bool) → Program Bytes State EntryContext`, `AspisBlitzRustCampW2Simulator.lean:13`). In each round `1..k`, `adv` queries the SHA-256 oracle `H : Bytes → State`, outputs an `EntryContext` (`program_id, accounts : Slice OwnedAccount, data : Slice U8, current_slot`, `AspisStage2Observed.lean:17-21`), and learns the single feedback bit `rustVerdict H c` (`AspisBlitzRustConvW5Caller.lean:207`), where `rustVerdict H c = true ↔ ∃ input, RustAccepts c H input`. Under `AspisContracts.RuntimeSha256Value.digest H`, `∃ o, observed (dig H) c = .ok (.Ok o) ↔ ∃ out, AspisX1...stage2_owned ... = .ok (.Ok out)` (`AspisStage2Observed.lean:121-125`). A ghost replay `shadow` (`AspisBlitzRustConvW2Logs.lean:20-27`) records the cumulative model log `r.log` without affecting feedback.
- **Adversary powers (UNAIDED ADVERSARY ONLY)**: Computationally unbounded oracle program (`adv : Adversary Bytes State EntryContext`); chooses all 7 `OwnedAccount` snapshots, `program_id`, `data`, and `current_slot` adaptively per round. **Crucial scope limit**: `adv` is strictly **unaided** — it has **NO honest-prover oracle and sees NO honest users' proofs**, and interacts with no Pool state. In the deployed system the attacker sees honest users' proofs and can resubmit or alter them; in that setting an extracted witness can be an honest user's own, which is the redirect game's job (F2), not unaided soundness. Consequently, any composition of `rust_campaign_soundness_final` with Pool custody covers ONLY campaigns with no honest proofs.
- **Budget parameters**: `k : ℕ` (`1 ≤ k`), `Q : ℕ`, with uniform all-verifier bound `budget : ∀ H V, ownReads V id adv H k [] [] ≤ Q` (`Q` excludes the verifier's own `≤ 1111` hashes per submission).
- **Probability space**: Uniform product over finite oracle table `h : {q // q ∈ embDomainF callerFilter2 D d adv k} → State` (extended outside by fixed `g : Bytes → State`) and uniform extractor coin vector `coins : GSConcreteByteDecoderBank.RawCoins` (`AspisBlitzRustFinal.lean:117-119`, `AspisBlitzRustEmbFinal.lean:288-294`).
- **Failure event**: `rustFails D d (shadow ...) coins` (`AspisBlitzRustEmbFinal.lean:281-284`): `∃ r ∈ runs, nodeFails D (rustRunView d r) coins`, i.e., some submission `r` has `r.reply = true` (`rustVerdict H r.context = true`) AND `AspisRR.RoundKS83.extractWords (callerImage d r.context).statement (wordsFromRun node D (rustRunView d r)) coins = none` (`AspisRRKSC2Observable.lean:14-17`, `AspisRRKS83Failure.lean:19-25`). Note that when `extractWords ... = some w`, `SemanticPublicWire.parsePublic ... = some decoded` and `SpendRelation.Rspend decoded w` holds by `returned_valid`.
- **Exact bound (on `main`)**:
  `AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 + 6 * ((Q + k * 1111 : ℕ) : ℚ)^2 / 2^256`
  (`BinCombinedMerkleCollision.kappa (Q + k * 1111)`, `BinCombinedMerkleCollision.lean:18`).
  For `Q, k ≤ 2^100`, the unrounded linear part inside `rust_campaign_soundness_split_filter3_clean` (`AspisBlitzRustCleanFinal.lean:244-254`) is about `(0.06·Q + 0.303·k + 0.1) / 2^100`; absorbing `kappa (Q + 1111 * k)` into `(Q + k) / 2^100` for all `Q, k` with `1 ≤ k` is NOT an existing lemma on `main` (it is proved as a new named lemma `rust_campaign_soundness_strict_d4` in Part 2, `proofs/end-to-end/E2EVerifierSoundness.lean`, alongside the unabsorbed form carrying `kappa`).
- **Axioms**: 27 total = 3 standard (`propext`, `Classical.choice`, `Quot.sound`) + 24 opaque `AspisX1` / `solana_pubkey` / `solana_sdk_ids` translated-library constants (`RustVerifierAudit.out:24-50`).
- **Hypotheses classified** (all six contract hypotheses stay as explicit hypotheses on `main`):

| Hypothesis | Source (`file:line`) | Class |
|---|---|---|
| `D : LiteralByteProtocol.Decoder`, `d : Input`, `g : Bytes → State` | `AspisBlitzRustCleanFinal.lean:199,209` | Scope / free parameter (arbitrary decoder, fallback input, outer oracle extension) |
| `ContractNe : AspisContracts.CoreArraySliceOps.sliceArrayNe` | `AspisBlitzRustCleanFinal.lean:200` | Library row (1 of 6 adopted Rust stdlib rows) |
| `ContractMap : AspisContracts.CoreArraySliceOps.arrayMap` | `AspisBlitzRustCleanFinal.lean:201` | Library row (2 of 6 adopted Rust stdlib rows) |
| `ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8` | `AspisBlitzRustCleanFinal.lean:202` | Library row (3 of 6 adopted Rust stdlib rows) |
| `ContractUnwrap : AspisContracts.CoreOptionResultCombinators.unwrapOrElse` | `AspisBlitzRustCleanFinal.lean:203` | Library row (4 of 6 adopted Rust stdlib rows) |
| `ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact` | `AspisBlitzRustCleanFinal.lean:204` | Library row (5 of 6 adopted Rust stdlib rows; 0 allocation-success rows) |
| `ContractClone : AspisContracts.TrustedStd.rangeClone` | `AspisBlitzRustCleanFinal.lean:205` | Library row (6 of 6 adopted Rust stdlib rows) |
| `hk : 1 ≤ k`, `budget : ∀ H V, ownReads V id adv H k [] [] ≤ Q` | `AspisBlitzRustCleanFinal.lean:206-208` | Scope / budget condition |
| Uniform random oracle `H` over `embDomainF` (built into `rustCampaignMass`) | `AspisBlitzRustEmbFinal.lean:288-294` | Model assumption (ROM for SHA-256) |

---

### 2. Pool Custody (SPL Token Pools and Native SOL Pools)

#### 2A. SPL Token Pool Custody

- **Headlines**:
  - Sequence solvency (base + checkpoint): `AspisRefine.BorrowFix58.sequence_solvency58` (`proofs/soundness/verifier-and-pool/refine/AspisCheckpointClass58.lean:130-137`).
  - Sequence solvency (with relayer-fee withdrawals): `AspisRefine.FeeL1.sequence_solvency_fee58` (`proofs/soundness/verifier-and-pool/refine/AspisFeeSeq58.lean:204-211`).
  - Layer-1 withdrawal: `AspisRefine.BorrowFix25.withdraw_layer1_25` (`proofs/soundness/relayer-updates/refine/AspisWithdrawLayer1Statement25.lean:72-82`).
  - Layer-1 fee withdrawal: `AspisRefine.FeeL1.withdraw_fee_layer1_30` (`proofs/soundness/verifier-and-pool/refine/AspisFeeL1Statement30.lean:67-77`).
  - Delivery carrier (v2 PQ notes): `AspisRefine.BorrowFix24.carrier_at_source25` (`AspisWithdrawCarrierSource25.lean:18-28`) and `AspisRefine.Carrier26.carrier_accepts26` (`proofs/custody/pool-v2-notes/lean/AspisDeliveryCarrierCheck26.lean`).
- **Game / state machine (CLASS-HYPOTHESIS SEQUENCE, NOT ARBITRARY TRANSACTIONS)**: Deterministic physical transition sequence `Transactions13 ts before after` over `ts : List ObservedTransaction13` (`PhysicalAccountState := Pubkey → AccountCopyV1`), paired with `observations : Observations1` (lists of scoped Token CPI receipts per transaction). **Important precision (a)**: `sequence_solvency_fee58` is NOT over arbitrary transaction sequences — it takes as an explicit hypothesis `classes : List.Forall₂ (TxClassFee58 pool token key initial) ts observations` (`AspisFeeSeq58.lean:158-167,210`), requiring every transaction in `ts` to belong to an analysed class (Pool deposits, Pool withdrawals, Pool fee-withdrawals, Pool checkpoints, foreign non-Pool/non-Token txs, non-Pool Token txs, or failed/aborted txs), and each class constructor carries premises of its own (`frozenRefuses49`, `tag12Packs47`, the `Raw6` complete-trace relation, `PoolRules45`, the fee withdrawal's antecedent `FeeAntecedent19w`, and `rowE : poolThenSomeUsize24`). Against an attacker who can submit arbitrary Solana transactions, an exhaustiveness theorem (`M-F1-9` below) is required.
- **Threaded invariant — Important precision (b)**: The ONLY invariant threaded through `Transactions13` in `sequence_solvency_fee58` is `Inv44` (`proofs/soundness/verifier-and-pool/refine/AspisTxClass44.lean:41`: `custodyConfigurationBytes (s key) = custodyConfigurationBytes initial ∧ Live11 (s key)` — the vault account's custody-configuration bytes equal the initial ones, and its SPL state byte is live 1 or 2). **There is NO marker set, NO commitment-tree roots, and NO note ledger in the threaded invariant.** The marker modules (e.g. `AspisStateMarkerAdmission`, `AspisStateDispatcherLogs5`) explicitly state `"target not yet established"` in their own module docs and lie in no headline's closure; no theorem proves that an accepted anchor root is an earlier root of the Pool's own trees.
- **Adversary / budget / probability space**: Deterministic (no adversary type, no budget, no probability space, no random oracle). Holds for every finite sequence `ts` satisfying the `List.Forall₂ (TxClassFee58 ...)` class hypothesis.
- **Failure event**: Violation of `SolvencyConclusion4` (`AspisVaultPhysicalStatement4.lean:98-103`).
- **Exact conclusion**:
  `∃ aBase aEnd : ℕ, vaultAmount1 (before key) = some aBase ∧ vaultAmount1 (after key) = some aEnd ∧ aBase + sequenceSum17 (deposits16 pool token key) observations ≤ aEnd + sequenceSum17 (debits16 pool token key) observations`.
  Per-transaction Layer-1 (`withdraw_layer1_25` / `withdraw_fee_layer1_30`) additionally proves:
  1. The sole Token CPI receipts are `TransferChecked` of `pub.amount * unit` to `a 13` (and `fee * unit` to `a 16` for fee withdrawal).
  2. `RegisteredProgram25` (account `a 8` decodes to a v1 or v2 registry entry naming `program = (a 9).key`) and `VerifierConclusion25`: `account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) = .ok (.Ok (some (reported, returnedBytes)))` with `reported = dispatch.selected_verifier = (a 9).key`, `instruction.data = dispatch.request_bytes`, 7 read-only accounts `[a 10, a 0, a 1, a 2, a 7, a 8, a 16]`, and `returnedBytes` decoding to `verified.authenticated.value`.
  3. `carrier_at_source25`: `require_delivery_carrier_v1` succeeded on `Instructions` sysvar `a 17`.
- **Axioms**: 3 standard axioms + opaque `AspisX2` / `solana_*` SDK & account-write boundary constants (`FundAxiomsV11.out:172,316,2546,3189`).
- **Hypotheses classified**:

| Hypothesis | Source (`file:line`) | Class |
|---|---|---|
| `init : Initial11 token mint pda initial`, `start : before key = initial` | `AspisFeeSeq58.lean:207-208` | Scope condition (valid initialized SPL vault account) |
| `thread : Transactions13 ts before after` | `AspisFeeSeq58.lean:209` | Model assumption (sequential Solana block execution) |
| `classes : List.Forall₂ (TxClassFee58 ...) ts observations` containing `WithdrawAntecedent18w` / `FeeAntecedent19w`, `Fixed10`, `rowE : poolThenSomeUsize24`, `rowF : frozenRefuses49`, `spl : tag12Packs47`, `PoolRules45`, `ForeignRules44`, `RawRules16`, `RUNTIME_CUSTODY21.preprocess13`, `S2TrustedSdkBorrow`, `RuntimeStackHeight` | `AspisFeeSeq58.lean:32-45,158-167,210`; `AspisWithdrawLayer1Statement18.lean:120-146` | Mixed: Solana runtime & SPL-Token semantics rows (`RUNTIME_CUSTODY21`, `SPL_LEGACY_EXEC21`, `PoolRules45`, `ForeignRules44`, `RuntimeStackHeight`), Rust/SDK library rows (`Fixed10`, `rowE`, `S2TrustedSdkBorrow`), and transaction-classification scope (`AtSuccessfulSites18`, `Raw6`) |
| Verifier CPI return (`invoke_for_return_data_v1` inside `SourceSites18` / `VerifierConclusion25`) | `AspisWithdrawLayer1Statement25.lean:25-37,65` | **Opaque external / abstract verdict** (NOT connected to `AspisX1` or STARK soundness) |

#### 2B. Native SOL Pool Custody

- **Headlines**:
  - Additive sequence solvency: `AspisRefine.NativeSol.native_physical_sequence_solvency_additive` (`proofs/soundness/verifier-and-pool/refine/AspisNativePhysicalSeq.lean:638-649`).
  - Ledger-threaded sequence solvency: `native_physical_sequence_solvency` (`:376`), `native_solvency_from_additive` (`:677`), `pool_initialize_dichotomy` (`:403`).
  - Layer-1 entrypoints: `native_deposit_entrypoint_layer1` (`AspisNativeEntrypoints.lean:124`), `terminal_entrypoint_stages` (`:351`), `native_withdraw_entrypoint_layer1`, `native_transfer_fee_entrypoint_layer1`, `native_withdraw_fee_entrypoint_layer1` (`AspisNativeTerminalEntrypoints.lean:279,359,449`).
- **Game / state machine (CLASS-HYPOTHESIS SEQUENCE, NOT ARBITRARY TRANSACTIONS)**: Deterministic `Transactions13 ts before after` paired with `deltas : List (Nat × Nat)` (note-unit `(deposited, withdrawn)` pairs, `1 unit = 10^6` lamports). **Not over arbitrary transaction sequences**: it takes as an explicit hypothesis `hClasses : List.Forall₂ (fun t dw => NativeObservedTxClass program_id vaultKey rentMin t dw.1 dw.2) ts deltas` (`AspisNativePhysicalSeq.lean:72-240,646`), classifying each step into one of 7 constructors (`nativeDeposit`, `nativeWithdraw`, `nativeTransferFee`, `nativeWithdrawFee`, `outsideDonation`, `nonVaultTx`, `failedTx`), each carrying its own entrypoint/boundary/post-state premises. The ONLY threaded invariants are `NativeVaultShape` (owner is `program_id`, data is 0 bytes) and `rentMin ≤ lamports` — **no marker set, no tree roots, no note ledger**.
- **Exact conclusion**:
  `NativeVaultShape program_id (after vaultKey) ∧ rentMin ≤ (after vaultKey).copied_lamports.val ∧ (before vaultKey).copied_lamports.val + sumDeposited deltas * 10^6 ≤ (after vaultKey).copied_lamports.val + sumWithdrawn deltas * 10^6`.
- **Hypotheses classified**:
  - Scope: `0 < rentMin`, `NativeVaultShape program_id (before vaultKey)`, `rentMin ≤ before.lamports`, `Transactions13 ts before after`, `List.Forall₂ NativeObservedTxClass ts deltas`.
  - Library / SDK rows: `PubkeyNeContract`, `PubkeyEqContract`, `VecIsEmptyContract`.
  - Runtime boundary rows: `AccountWriteBoundary.transferLamportsPoolFnV2`, `SolanaRuntime.nativeVaultOutsideRuleV2`.
  - **Key gap in Native SOL Layer-1**: `terminal_entrypoint_stages` (`AspisNativeEntrypoints.lean:395`) unpacks `process_pair_forest_terminal_with_host_v1` and **discards** the `verify_terminal_v1` return witness (`obtain ⟨⟨rVer, host1⟩, _, hEntry⟩`). Thus, unlike SPL's `withdraw_layer1_25` / `withdraw_fee_layer1_30`, the native-SOL Layer-1 headlines do not yet even expose `VerifierConclusion25` or `RegisteredProgram25` in their conclusions.

---

### 3. Browser-Page Many-Payment Privacy

- **Headline**: `PTOP.R2L.Rel2.privacy_browser_page_release` (`proofs/privacy/real-prover/release/Rel2RelBrowser.lean:65-190`) and rounded corollary `privacy_browser_page_release_rounded` (`:194-304`).
- **Non-vacuity exhibit**: `PTOP.R2L.Rel2.privacy_two_exhibited_payments_browser_page_release` (`Rel2Exhibit.lean`), discharging all non-library hypotheses on two real payments (a withdrawal and a private transfer) with the shipped OPFS nonce-file store `pageNonceFileStore`.
- **Game / state machine**: Adaptive `PostCampaign` (`proofs/privacy/real-prover/publication-fixes/FixChainPost.lean:38-50`) against a **fixed list** `U : List RealCompiledPayment` of honest payments with pairwise distinct public inputs (`hdistinct`). The adversary may issue:
  - `.ask q` (direct SHA-256 random-oracle query),
  - `.call r deliver` (ask honest browser page function `WrapD.spend.browser_prover.prove_payment_for_publication_with_digest` via `emittedWrapDCampaignObs` to prove a scheduled honest payment `r`, observing either post-processed `Reply PubOut` including attempt count and proof bytes or `none`),
  - `.prove x w` (run own prover on attacker-chosen `(x, w)`),
  - `.submit code` (submit a proof wire to the model verifier `D` and learn its boolean verdict),
  - `.advance ctx` (advance context, fixed to `Unit`).
  Compares the real execution (`L_upload` over `emittedWrapDCampaignObs` with 15-piece upload randomness) against a simulator (`L_ideal` over `pexecution RPq env .simulated` whose simulator `V1Close.simLaw` / `simulateP` sees ONLY the public data of `U` and wallet availability state, and reprograms the random oracle on the call's replay log).
- **Adversary powers**: Computationally unbounded adaptive tree `C'` bounded syntactically by `CBoundedPost C' q k n p` (`FixChainPost.lean:63-72`). Cannot choose new honest payment witnesses or statements dynamically outside the pre-fixed list `U`.
- **Budget parameters**: `q` (direct RO queries), `k` (model verifier submissions), `n` (honest prove calls, `1 ≤ n ≤ 2^20` for rounded bound), `p` (attacker own-prove calls), plus initial nonce-store cardinality `L = (seen s0).card` (`L ≤ 2^80` for rounded bound).
- **Probability space**: Finite product laws `L_upload` (real) and `L_ideal` (simulated) over random-oracle tables, per-attempt wallet randomness (`walletMu`, `walletNu`: 8 keys of ≥190-bit min-entropy + 256 uniform 256-bit roots/salts per call), own-prove tape law, and upload chunking randomness (`Rel2RelBrowser.lean:168-174`).
- **Failure event**: Arbitrary boolean distinguisher `test : Bool × List (PostSeen ...) → Prop` on the adversary's final decision bit and full observable transcript; metric is `distributionDistance (L_upload.mass ...) (L_ideal.mass ...)`.
- **Exact bound**:
  - Unrounded (`privacy_browser_page_release`): `releasePrivacyBound q k n p (seen s0).card` (`Fix31RelBound.lean:44-71`), equal for `1 ≤ n` to:
    `n·B·(2^-159 + 2^-185 + 2^-189) + n·(2^-107 + 2512·2^-159 + 112·2^-190 + 2^-199) + 384·n(n-1)·2^-190 + 3n²·(T·(2^-186 + 107080·2^-256) + 28676024·2^-256) + 4n(8n-1)·(2^-192 + 2^-256) + 8nL·2^-256 + 40n·2^-256`,
    where `B = q + 1111k + 56846432p + 28424742n` and `T = B + 1437n + 1`.
  - Rounded (`privacy_browser_page_release_rounded`, for `1 ≤ n ≤ 2^20`, `(seen s0).card ≤ 2^80`): `((q + k + n + p : ℕ) : ℚ) / 2^100`.
- **Axioms**: 41 total = 3 standard + 38 opaque `ProverAspis` / `zeroize` / `getrandom` / Rust stdlib constants (`ReleaseHeadline_Rel2RelBrowser.out:70-110`).
- **Hypotheses classified** (43 explicit `Prop` hypotheses, `Rel2RelBrowser.lean:66-130`):
  - **Library rows (31)**: 19 Class A stdlib rows (`arrayMapProver`, `StdVecTryReserveExactRows72Success`, `count_ones`, `trailing_zeros`, `rangeUsizeProver`, `pairUsizeEqProver`, `sort_unstable`, `dedup`, `OptionTryBranchSome`, `reverse_bits`, `tryReserveContents`, `GlueSortUnstableU16Total`, `GlueVecDedupU16Total`, `StdMemTake*` ×3, `StdRangeCloneUsizeTotal`, `StdOptionEqU64`, `StdResultUnwrapOrElseCircle`) + 12 Class A7 `zeroize` rows (`ZeroizingArray32ZeroizeRow`, `ZeroizingArrayRow 32/64`, `ZeroizingAsRef32Row`).
  - **Allocation rows (6)**: `hAlloc57`, `halloc` (`Stage4AllocSuccess`), `havail8`, `reserve72`, `weights_total`, `evaluation_total`.
  - **Store / randomness / platform model assumptions**: `wc : WalletStoreContractLive stStore seen availState ioOk ioNext` (discharged for `pageNonceFileStore` and `inMemoryPairKeyStore`), fixed pre-attack `rngCap`, `availTail`, `failure`, `hA`, ROM for SHA-256, `walletMu`/`walletNu` product entropy law.
  - **Code facts taken per payment**: `returned : ∀ r ∈ U, I3.CompileReturn32 r.payment r.compiled` (compilation of payment succeeds in translated 32-bit prover; discharged for the 2 payments in `Rel2Exhibit.lean`).
  - **Scope conditions**: `c0 ∈ U`, `hdistinct` (pairwise distinct public inputs), `CBoundedPost C' q k n p` (plus `1 ≤ n ≤ 2^20`, `(seen s0).card ≤ 2^80` for rounded).
  - **Note on verifier in privacy game**: `.submit` queries the **model** verifier (`D`), NOT `AspisX1` (`rustVerdict`) and NOT the Pool (`AspisX2`).

---

### 4. Redirect Resistance (Copied / Spliced Proofs)

- **Headline**: `AspisRRPageOut3Contract.redirect_resistance_wallet7_contract` (`proofs/redirect-resistance/page-function/AspisRRPageOut3Contract.lean:79-208`), together with `redirect_resistance_wallet7_averaged_public_aux` (`AspisRRPageOut3Final7.lean:1331`), which allows randomly drawn honest payments with the attacker's strategy depending only on public details (still not adaptive).
- **Game / state machine**: Adaptive `OwnCampaign` (`AspisRROwnFreeDefs.lean:16-30`) against a **fixed** `schedule : List CompiledPayment` (`schedule.length ≤ 2^20`) with injective public inputs (`distinct`). The adversary runs `.ask` (SHA-256), `.call r deliver` (invokes the translated browser wallet function `Fwallet`, `AspisRRPageOut3Call.lean:164`, which is built on `emittedWrapDCallStep → PTOP.R2L.WrapDCore.emittedWrapDCall`, and inside that on `WrapD`'s `prove_masked_retrying_from_timed_with_digest` with `WrapD`'s `NonDegenerateCheck` plus `&mut store` persistence; `ProverAspis` appears only in argument types converted by `WrapDCore.fromProver*`, so the redirect chain and the privacy chain are over the **SAME emitted `WrapD` function**), `.prove x w` (runs arbitrary bounded `own` program), `.submit code` (produces `EntryContext` and submits to the **translated Rust verifier** `rustVerdict` = `AspisX1`!), and `.advance`. Executed via `fnLog` (`AspisRRIdxGameDefs.lean:104-119`).
- **Five scope limits from Hostile Audit 4 (`history/audits/redirect-page-4/RR-HOSTILE-AUDIT-4-RECORD.md` on `main`) — any end-to-end statement built on this theorem inherits all five**:
  1. **Opaque errors with visible attempt index**: `emittedWrapDReplyAndStore` and `Fwallet` collapse all distinct error variants (`GetRandom`, `StoreIo`, `DuplicateMaskNonce`, `RetryExhausted`, post-retry `pack`/`verify`, `dupAbort`) into opaque `none`; on success, `(proof, selected_account_index)` and the attempt index `k` are visible.
  2. **Pre-draw non-adaptive faults and upload split**: `rngCap`, `avail`, `failure`, `ioOk`/`ioNext`, and the per-call upload split `(base, program)` are fixed prior to the random draw (non-adaptive).
  3. **Witness-term budget shift**: the witness-hardness term `ε_WH` is evaluated at shifted budget `pageOutBudget b` (`work = b.work + 1526 * b.calls`, not `b.work`, in `permMean`/`mean` form), and the range hypothesis `hw` is `b.work + 1526 * b.calls ≤ 2^100`.
  4. **Minimum-calls guard**: `walletTotalError7_contract_shape` requires `hc1 : 1 ≤ b.calls`.
  5. **Retained premises**: `WalletStoreContractLive`, `hseen0 : (seen s0).card ≤ 2^80`, the allocation rows (`hAlloc57`, `halloc`, `havail8`, `reserve72`), and ~25 prover library rows (plus the 6 verifier library rows) are retained as explicit hypotheses.
- **Adversary powers**: Computationally unbounded adaptive `OwnCampaign`, bounded structurally by `OwnInClass own b A` (`AspisRROwnFreeDefs.lean:109-113`), where `own`'s oracle reads are charged to `b.work`.
- **Budget parameters**: `b : HonestCall.Budget` with `b.work`, `b.submissions`, `b.calls`, subject to `b.work + 1526 * b.calls ≤ 2^100`, `b.submissions ≤ 2^100`, `1 ≤ b.calls ≤ 2^20`, `schedule.length ≤ 2^20`, `(seen s0).card ≤ 2^80`, `simInitial.nonces.length ≤ 2^32`.
- **Probability space**: `uploadLawInd` over `dom` (finite oracle support covering `idxTableCarrier`), wallet randomness, and upload randomness (`AspisRRPageOut3Contract.lean:189`).
- **Failure event**: `IdxRedirectContract realSourceParser (fnLog ...)` (`AspisRRIdxGameDefs.lean:122-149`): there exists a submission `k` in the visible log with `rustVerdict` returning `true`, parsing via `realSourceParser` (`SemanticPublicWire.parsePublic`) to a statement `s`, such that `s ∉ honestBook` (not an honest statement) AND `∃ u ∈ honestBook, shares realSourceParser s u` (same nullifier as a delivered honest statement!).
- **Exact bound**:
  `lawPage.mass (IdxRedirectContract ...) ≤ ((b.work + b.submissions + b.calls : ℚ) / 2^100) + permMean (fun s => mean (fun c' => witnessAdvantageAnyX RPL_s.base realSourceParser RelS lawB_s (witnessAdversaryFirst ...)))`.
  The second term (`ε_WH`) is the average probability that an explicit reduction `witnessAdversaryFirst` (running the attacker + auxiliary simulator `RP_L` + fast extractor `extFast`) recovers a valid `Rspend` witness for any honest nullifier given only public data. **No numerical bound or running-time bound is proved for this second term.**
- **Axioms**: 65 total = 3 standard + 62 opaque `AspisX1`, `ProverAspis`, `solana_*`, `zeroize`, `getrandom`, Rust stdlib constants (`ReleaseHeadline_AspisRRPageOut3Contract.out:59-123`).
- **Hypotheses classified**:
  - **Library rows**: 25 prover stdlib/zeroize rows (`Rel2RelBrowser`'s rows plus `intoIter`, `htry_arr`, `guard2`, `hRevSpec`) + 6 verifier stdlib rows (`ContractNe`, `ContractMap`, `ContractAny`, `ContractUnwrap`, `ContractReserve`, `ContractClone`).
  - **Allocation rows**: `hAlloc57`, `halloc`, `havail8`, `reserve72`, `haw`, `hae`.
  - **Store / randomness / model assumptions**: `wc : WalletStoreContractLive`, `side : Multi.ScheduleSide`, `hinitEmpty`, fixed `rngCap`/`avail`/`failure` schedules (`havBelow`, `havFail`), `hok : InterpOK interp` (polynomial interpolation oracle used by `extFast`), ROM for SHA-256.
  - **Per-schedule code / model facts**: `returned` (`I3.CompileReturn32`), `htg`, `hg4`, `hearly`, `hrowsTag`, `hsuff` (guard sufficiency: `traceGuard ∧ guard4 → publicCheck`).
  - **Scope / budget**: `distinct`, `hseen0`, `hw`, `hs`, `hc`, `hc1`, `hm_len`, `hinit_sim`, `hA : OwnInClass own b A`, `hdom` (support containment).
  - **Non-vacuity status in this release**: The two-payment exhibit for redirect resistance is **absent from this release** (`PIN-RECORD.md:148`; README §"What is left": *"to give Lean a concrete list of payments that meets the copied-proofs theorem's conditions together"*).
  - **Environment collision**: `Rel2RelBrowser` (privacy, via `WireMultiStartPrivacy`) and `AspisRRPageOut3Contract` (redirect, via `MultiStartPrivacy`) both define `ManySpend.MultiStartPrivacy.privacy_starts` with incompatible types and **cannot currently be imported into the same Lean file** (`PIN-RECORD.md:149`, `make_release_audit.py:40-42`).

---

## (b) The Real System: What Actually Happens to a Payment on Chain

Traced directly from `crates/aspis-wallet/src/spend.rs`, `programs/aspis-pool/src/pair_forest.rs`, `programs/aspis-pool/src/pair_forest_dispatch.rs`, `programs/aspis-pool/src/nullifier.rs`, `programs/r1-cost-probe/src/r1_pool_adapter_owned.rs`, `programs/r1-cost-probe/src/r1_pool_adapter.rs`, and `build/programs/build-programs.sh`.

### Deployed Programs & Translations

| Component | Deployed Binary (Pinned ELF / Wasm) | Build Features | Lean Translation |
|---|---|---|---|
| Verifier | `aspis_r1_cost_probe_program.so` (`a4ce4742…`) | `aspis` (enables `one-tx`) | `AspisX1` (`verifier.json`: exact same features `aspis`) |
| Pool | `aspis_pool.so` (`c9d21cc1…` v0 / `daae4b10…` devnet sBPFv3) | `r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit` | `AspisX2` (`pool.json`: exact same features) |
| Registry | `aspis_registry.so` (`7ad46f0d…`) | default | **Not translated** (only its account formats are decoded in `AspisX1`/`AspisX2`) |
| Upload buffer | `aspis_upload.so` (`9b2ab3d4…`) | default | **Not translated** (proof buffer is arbitrary read-only account snapshot) |
| Browser Prover / Page | `demo_solflare_browser_bg.wasm` (`c969b643…`) | `wasm32`, `release-quick` | `ProverAspis` (quick) + `WrapD` (`prove_payment_for_publication_with_digest`) |

### Step-by-Step Execution of a Real Payment

1. **Deposit (public → shielded)**:
   - User invokes `aspis_pool::process_pair_forest_deposit_with_runtime_v1` (`pair_forest.rs:1196`).
   - Pool decodes `(owner_key, amount, salt)` and computes on chain `commitment = pool_v1_note_commitment(owner_key, amount, master.identity.asset_id, salt)` (`pair_forest.rs:1288-1293`) using Poseidon2 over M31 (`amount < 2^30`, unit = `10^6` lamports for SOL or `value_unit_from_decimals` for SPL).
   - Pool picks `lane_id = deposit_lane(commitment) ∈ 0..7`, forms single-output pair leaf `(commitment, 0)`, transfers `amount * unit` from depositor into the pool vault (SPL `TransferChecked` or System transfer to native vault PDA), verifies exact balance delta, and appends the leaf to `lane` + root history page.
   - Periodically, a permissionless checkpoint instruction (`process_pair_forest_checkpoint_v1`) hashes the 8 lane roots into a new `PoolV1PairForestCheckpointV1` account with `global_root` and `checkpoint_sequence`.

2. **Client Proving (browser, off-chain)**:
   - Wallet selects an unspent note under a retained `checkpoint.global_root`, compiles the payment (`PoolV1PairForestMergedC1CompilationV1`), encrypts output note(s) using X-Wing (X25519 + ML-KEM-768) + ChaCha20-Poly1305 (recipient) and symmetric key (change), and hashes the delivery ciphertext with SHA-256 into `delivery_digest` inside the public payment struct.
   - Browser calls `WrapD::spend::browser_prover::prove_payment_for_publication_with_digest` (`crates/aspis-wallet/src/spend.rs:929-979`): runs `prove_masked_retrying_from_timed_with_digest` (up to 8 attempts with `NonDegenerateCheck`, reserving each attempt's random nonce in the OPFS nonce store so no nonce is reused), packs the 55,815-byte Circle STARK proof, self-verifies via `one_tx::verify_unobserved`, prepends the candidate `verified_afterstate`, and returns `Publication { proof, selected_account_index, attempts, audit }`.
   - Wallet sends the proof, ASQ8 request, and encrypted delivery carrier payload to the **relayer**.

3. **Relayer Upload & Atomic Settlement (18 transactions on Solana)**:
   - Relayer sends 1 setup tx + 15 chunk-upload txs to `aspis_upload` populating a read-only proof buffer account (`[candidate_afterstate || 55,815-byte proof]`).
   - Relayer sends **1 atomic settlement transaction** containing two instructions:
     - **Ix `i-1` (delivery carrier)**: publishes the encrypted note ciphertexts (v2 PQ-notes format) as instruction data to the Pool's no-op carrier entrypoint.
     - **Ix `i` (terminal settlement)**: invokes `aspis_pool::process_pair_forest_terminal_with_host_v1` (`pair_forest.rs:2476-2526`):
       1. **`load_terminal_inputs_v1` (`pair_forest.rs:2529-2591`)**: decodes ASQ8 `request` (`PoolV1PairForestTerminalRequestV1`) and bump hints; decodes `master` (`a[0]`), `checkpoint` (`a[1]`), `lane` (`a[2]`); computes `output_lane(request.public.nullifier())`; runs `validate_pair_forest_request_accounts_v1` (`pair_forest.rs:1996-2057`), enforcing `request.pool_program == program_id`, `pool == master.key`, `deployment == master.deployment_domain`, `asset_id == master.asset_id`, `checkpoint.master == pool`, `checkpoint.checkpoint_sequence == anchor_sequence`, `checkpoint.global_root == anchor_root`, `lane` PDA match, `fee_amount < 2^30`, and `destination ≠ 0` on withdrawal.
       2. **`prepare_terminal_marker_v1` (`pair_forest.rs:2718-2813`)**:
          - `require_delivery_carrier_v1` checks Ix `i-1` via `Instructions` sysvar matches `delivery_digest`.
          - Computes deterministic nullifier marker address `create_with_seed(master, pack_7bit(SHA256("aspis-marker-seed-v1" || master || canonical_nullifier)[0..28]), pool_program)` (`nullifier.rs:53-150`); verifies the marker account is fresh/zeroed (rejecting any already-occupied marker to stop double-spends).
          - Plans withdrawal transfer (`amount * unit` to `destination`) and/or relayer fee transfer (`fee * unit` to `fee_payout`), checking vault/destination accounts, mints, authorities, and rent-exemption (`vault.rs`).
          - Allocates/creates the marker account via System CPI if needed.
       3. **`verify_terminal_v1` (`pair_forest.rs:2816-2875`)**:
          - `plan_pair_forest_terminal_dispatch_v1` (`pair_forest_dispatch.rs:155-268`) re-encodes `request` to `request_bytes`, authenticates `verifier_program` (`a[9]`) against `master.verifier_policy` and the two registry accounts (`a[7], a[8]`) at `current_slot`, and checks account distinctness/ownership.
          - Invokes `selected_verifier` via `invoke_for_return_data_v1` (`pair_forest_dispatch.rs:290-429`) with instruction data `request_bytes` and 7 read-only accounts `[proof (a[10]), master (a[0]), checkpoint (a[1]), lane (a[2]), registry (a[7]), entry (a[8]), verifier_checkpoint (a[16])]`.
          - **Verifier execution (`aspis_r1_cost_probe_program`, `r1_pool_adapter_owned.rs:523-568,620-639`)**: snapshots the 7 accounts, checks `accounts.len() == 7` and magic `"ASQ8"`, runs `validate_asq8` (decodes `request` from `data`, authenticates pool/registry/entry at `Clock::get()?.slot`, scans `proof` buffer for `candidate_afterstate`, reconstructs `statement : PoolV1PairForestTerminalStatementV1`), validates `statement`, computes `statement.semantic_public()` (`SemanticPublic`, whose `public_bytes` serialize variant, anchor root, nullifier, asset id, outputs, lane transition, pool, deployment domain, destination, fee, fee payout, delivery digest, anchor sequence), runs `verify_unobserved(semantic_public, proof_bytes, SolanaDigest)` (Circle STARK over M31 with SHA-256 transcript & 22-query Merkle multiproofs, ≤ 1,111 SHA-256 calls), and calls `emit_result(&statement)` returning the 792-byte `ASR8` `PoolV1PairForestTerminalResultV1` via `sol_set_return_data`.
          - Pool checks `returned_program == selected_verifier`, decodes `ASR8`, and runs `validate_authenticated_terminal_result_v1` (`pair_forest.rs:2202-2233`: full statement-vs-result equality check; note `pair-forest-direct-result-audit` is off in deployed features).
       4. **`settle_terminal_withdrawal_v1` & `settle_terminal_fee_v1` (`pair_forest.rs:2503-2509`)**: moves exact `amount * unit` from vault to `destination` and `fee * unit` from vault to `fee_payout` (SPL `TransferChecked` CPI or Pool-owned native lamport transfer), re-reads accounts, and enforces exact pre/post balance deltas.
       5. **`write_terminal_accounts_v1` (`pair_forest.rs:2510-2525`)**: writes updated `lane` state (with `result.verified_afterstate`), updates root-history page, writes the non-zero nullifier marker bytes (permanently marking `nullifier` spent), and emits `ASR8` return data.
   - Relayer sends 1 final tx to close the temporary upload buffer and reclaim rent.

4. **What is published on chain / visible to the relayer**:
   - On chain: deposit amounts + commitments + lanes; for each spend: ASQ8 public statement (nullifier, anchor root/sequence, asset id, pool, deployment domain, change commitment, recipient commitment OR withdrawal amount + destination, fee + fee payout, delivery digest), 55,815-byte proof + candidate afterstate, encrypted note ciphertexts, updated lane state, nullifier marker, and transfer amounts.
   - To the relayer (beyond on-chain data): IP/network timing, the winning attempt index `attempts ∈ 1..8`, and any refused/aborted submission before broadcast.

---

## (c) The Unified End-to-End Security Experiment

Define **one** experiment `Exp_E2E(A; H, coins_honest)` parameterised by a single SHA-256 random oracle `H : Bytes → State`, honest-user randomness `coins_honest`, and a single adversary `A`. The condition that the `i`-th vault-touching transaction's verifier call is the adversary's `i`-th campaign submission, evaluated under **one** oracle `H` for the whole transaction sequence, is a **modelling choice of the experiment** (not bookkeeping and not a proved fact):

### Participants and State

- **On-chain state `Σ`**: Solana account state `PhysicalAccountState` containing initialized Pool master(s) (SPL and/or native SOL), vault(s), 8 lane trees, checkpoint history, root-history pages, nullifier markers, registry accounts, and external token/SOL accounts, plus the Pool program (`AspisX2`), Verifier program (`AspisX1`), and System/SPL-Token runtime semantics.
- **Honest users**: Hold private wallets (spending keys `sk`, OPFS/in-memory nonce stores `s_u`, X-Wing decryption keys, unspent note sets). Honest users may:
  1. **Deposit** an amount `v` into a pool (submitting a valid deposit tx that creates an honest note `(pk(sk), v, asset, salt)`).
  2. **Pay / Withdraw** an unspent honest note by running the browser page's translated prover (`WrapD` / `ProverAspis` quick build) against a current on-chain checkpoint root and handing the resulting proof, public statement, attempt count, and encrypted note ciphertext to the relayer (controlled by `A`).
- **Adversary `A`**: Controls the relayer and network, sees every on-chain state update, every uploaded proof chunk, every encrypted note ciphertext, and every honest user's submission to the relayer (including attempt count and `⊥` refusals); may act as a user (making its own deposits, computing its own proofs with `own_prove` calls, submitting arbitrary Solana transactions — Pool, Verifier, Token, or foreign — in any order, censoring, delaying, reordering, splicing, or modifying honest proofs); and makes arbitrary queries to `H`.
- **Work metric (D4 contract)**:
  - `Q`: total adversary SHA-256 queries (direct + inside own-prove computations),
  - `k`: total transactions / verifier invocations submitted by `A`,
  - `n`: total honest spend proofs generated and observed by `A`,
  - `p`: total attacker own-prove calls (if counted separately from `Q`, otherwise folded into `Q` as in `OwnInClass`).
  Total D4 work budget is `W = Q + k + n + p`.

### Separate Failure Events (as Required by the Contract)

1. **(F1) FUNDS (Solvency, No Inflation, No Double-Spend, No Theft)**:
   - **(F1a) Physical Vault Solvency & Proof-Backed Debits**: Either vault conservation fails (`vault_before + total_deposits > vault_after + total_Pool_debits`), OR some committed Pool debit (withdrawal of `amount` to `dest`, or fee of `fee` to `payout`) occurs without a valid extracted spend witness `w : Wspend` satisfying `Rspend decoded w` for the exact statement paid on by the Pool.
   - **(F1b) Conservation / No Inflation & No Double-Spend**: Over any transaction sequence from an empty pool, `total_withdrawn + total_fees + sum(unspent_valid_notes) > total_deposited` (or any note is spent twice, or any withdrawal pays a destination/amount/pool/deployment other than the proved statement's).
   - **(F1c) No Theft of Honest Funds**: Adversary's net extraction (`adv_withdrawn + adv_fees`) exceeds adversary's net deposits (`adv_deposited`) plus honest-to-adversary payments, i.e., an honest user's unspent note is spent without the honest user authorising that exact statement.
2. **(F2) REDIRECT**: A committed Pool terminal transaction (or accepted Rust verifier invocation) settles a statement `s` that was NOT produced by any honest user, yet shares a nullifier with some honest user's generated spend proof.
3. **(F3) PRIVACY**: `A` distinguishes the real execution of honest users' spends from an ideal execution in which every honest spend's STARK proof is produced by a simulator given only the public statements and wallet availability state (and every honest note ciphertext is replaced by an encryption of zeros / ideal ciphertext under X-Wing + ChaCha20-Poly1305).
4. **(F4) AVAILABILITY (Completeness)**: An honest user holding a valid unspent note under a retained checkpoint root fails to produce an accepted proof, or a valid proof submitted honestly is rejected by the deployed verifier/pool. **Note**: Completeness is **not in this release** (`PIN-RECORD.md:135,153`; 338 completeness modules were archived pending recompilation against the quick prover).

---

## (d) Target End-to-End Theorems, Paper Derivations, and Concrete Gaps

### 1. Target F1 (Funds)

#### Lean-Shaped Statement (Full F1: Soundness + Custody + UTXO Conservation)

```lean
-- Desired Full F1 Theorem (schematic):
theorem e2e_funds_security
    (pool token vaultKey mint pda verifierProg : Pubkey)
    (stdVerifier : VerifierStdRows6)        -- 6 AspisX1 stdlib rows
    (stdPool     : PoolCustodyRows)          -- AspisX2 + Solana runtime + SPL-Token rows
    (cpiRow      : RuntimeCpiVerifierRow verifierProg) -- Solana CPI invokes AspisX1.stage2_owned
    (shaRow      : RuntimeSha256Value)       -- Solana sha256 syscall = random oracle H
    (adv : E2EPoolAdversary pool token vaultKey) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ H, advOwnReads adv H k ≤ Q) :
    -- (1) Physical vault conservation holds on every run (deterministic):
    (∀ H, SolvencyConclusion4 pool token vaultKey (obs adv H k) (before adv H) (after adv H k)) ∧
    -- (2) Proof-backed debits (probabilistic, over H and extractor coins):
    Pr_{H, coins} [∃ tx ∈ committedPoolDebits adv H k,
      ¬ ∃ w : Wspend, Rspend (poolTxToModelPublic tx) w ∧
        payoutMatchesStatement tx w]
      ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 + 6 * ((Q + 1111 * k : ℕ) : ℚ)^2 / 2^256 ∧
    -- (3) Full UTXO no-inflation / no-double-spend (requires Poseidon2 CR + 224-bit marker CR):
    Pr_{H, coins} [totalWithdrawn (obs adv H k) + totalFees (obs adv H k) > totalDeposited (obs adv H k)]
      ≤ ((Q : ℚ) + (k : ℚ)) / 2^100 + 6 * ((Q + 1111 * k : ℕ) : ℚ)^2 / 2^256
        + ε_marker_224(Q, k) + ε_poseidon2_CR(adv, ext)
```

#### Paper Derivation of F1 from Existing Headlines

1. **Step 1 (Custody Layer-2 — existing, under class hypothesis)**: `AspisRefine.FeeL1.sequence_solvency_fee58` (`AspisFeeSeq58.lean:204`) gives `SolvencyConclusion4`: `aBase + total_deposits ≤ aEnd + total_debits` deterministically for every sequence `ts` satisfying the class hypothesis `List.Forall₂ (TxClassFee58 pool token key initial) ts observations`, threading `Inv44` (`AspisTxClass44.lean:41`: custody configuration bytes + `Live11`; no marker set, no tree roots, no note ledger). For Native SOL, `native_physical_sequence_solvency_additive` (`AspisNativePhysicalSeq.lean:638`) gives additive lamport conservation under `List.Forall₂ NativeObservedTxClass ts deltas`, threading `NativeVaultShape` and `rentMin ≤ lamports`.
2. **Step 2 (Custody Layer-1 — existing for SPL; direct entrypoint extraction for Native SOL)**: For every withdrawal or fee-withdrawal transaction in `ts`, `withdraw_layer1_25` (`AspisWithdrawLayer1Statement25.lean:82`) and `withdraw_fee_layer1_30` (`AspisFeeL1Statement30.lean:77`) prove:
   - exact debits are `pub.amount * unit` (to `destination`) and `fee * unit` (to `fee_payout`), AND
   - `VerifierConclusion25`: the Pool invoked `account_write.invoke_for_return_data_v1` on the registered verifier `(a 9).key` with `data = dispatch.request_bytes` and the 7 read-only accounts `[a 10, a 0, a 1, a 2, a 7, a 8, a 16]`, receiving `returnedBytes` that decode to `verified.authenticated.value`.
3. **Step 3 (CPI Dispatch + Request/Statement Alignment — NEW)**:
   - Under the Solana CPI runtime row (`RuntimeCpiVerifierRow`, or for Native SOL the parametric host `oracleTerminalHost` calling `AspisX1`'s `Stage2.entry`), the Pool→Verifier call succeeding implies `AspisX1.r1_pool_adapter.owned.stage2_owned c.program_id c.accounts c.data c.current_slot = .ok (.Ok out)` for the snapshotted `c : EntryContext` with `c.data = dispatch.request_bytes`.
   - Under `RuntimeSha256Value.digest H`, `observed_runtime_iff` (`AspisStage2Observed.lean:121`) turns `stage2_owned = .ok (.Ok out)` into `rustVerdict H c = true`.
   - On our own code (no trust row): `AspisX2`'s `encode_pool_v1_pair_forest_terminal_request_v1` followed by `AspisX1`'s `decode_pool_v1_pair_forest_terminal_request_v1` recovers the identical request fields; `validate_asq8` + `reconstruct_asq8_statement` + `semantic_public` preserves those fields into `pub : EmittedPublic`; and `AspisRefine.Semantic.public_semantic_projection` (`AspisSemanticPublicProjection.lean:30`) identifies `SemanticPublicWire.parsePublic mpub.pubBytes = some decoded` with `decoded : R0P.Public M31Exact` carrying the exact `amount`, `fee_amount`, `nullifier`, `anchor`, `assetId`, `change`.
4. **Step 4 (Campaign Soundness + Extractor Validity — existing, UNAIDED ADVERSARY ONLY)**:
   - Projecting an **unaided** `k`-tx Pool campaign (no honest-prover oracle and no honest users' proofs) to an `AspisBlitzRustCampW2.Adversary Bytes State EntryContext` (submitting each terminal tx's verifier `EntryContext`, or a rejected dummy context for non-terminal txs; `≤ Q` adversary own oracle queries, `k` submissions), `AspisBlitzRustClean.rust_campaign_soundness_final` (`AspisBlitzRustCleanFinal.lean:198`) proves that except with probability `≤ (Q + k)/2^100 + kappa(Q + 1111*k)` (and `≤ (Q + k)/2^100` once `kappa` is absorbed via a named lemma over `rust_campaign_soundness_split_filter3_clean`), for EVERY accepted `EntryContext` `r` in the campaign, `extractWords (callerImage d r.context).statement ... coins = some w`.
   - By `GSByteJointSpendExtractor.returned_valid` (`GSByteJointSpendExtractor.lean:32`), `SpendRelation.Rspend decoded w` holds for every such debit simultaneously.
   - **What Steps 1–4 conclude (and do NOT conclude)**: Under the class hypothesis and for an unaided adversary, physical vault conservation holds and every debit in the observations is backed by an accepted proof whose public statement names that payout (and, by soundness, except with the stated probability, by a valid spend witness for that statement). Without `M-F1-5`, `M-F1-6`, and `M-F1-9`, this does **NOT** prove "funds are safe", "no theft", or "no double spend": the same note can back two debits, a debit can be proved against a root that was never the Pool's, an attacker could submit a transaction outside the analysed classes, and honest-user proofs are absent.
5. **Step 5 (Class Exhaustiveness + UTXO Value Conservation — MISSING)**:
   - Need class exhaustiveness (`M-F1-9`), sequence-level nullifier-marker persistence + uniqueness (`M-F1-5`), sequence-level commitment-tree / checkpoint root authenticity (`M-F1-6`), and Poseidon2 collision resistance (`M-F1-7`) to deduce `total_withdrawn + total_fees ≤ total_deposited` over arbitrary transaction sequences.
   - To additionally deduce no theft of honest users' notes when honest traffic is present, need honest-note unspendability = F2 (redirect resistance + witness hardness + withdrawal payout/destination binding `M-F2-7`) + note-encryption confidentiality (`M-F2-6`).

#### Concrete Missing Pieces for F1

| ID | Missing Piece | Precise Statement | Kind | Existing Modules Used |
|---|---|---|---|---|
| **M-F1-1** | `RuntimeCpiVerifierRow` (Pool→Verifier CPI dispatch) | When `AspisX2.account_write.invoke_for_return_data_v1 ix infos = .ok (.Ok (some (reported, ret)))` with `ix.program_id = verifierProg`, there exists a snapshotted `c : EntryContext` with `c.program_id = verifierProg`, `c.data = ix.data.slice`, and `out` such that `AspisX1...stage2_owned c.program_id c.accounts c.data c.current_slot = .ok (.Ok out)` and `out.val = ret.val`. | New runtime trust row (Solana CPI boundary between two separate SBF programs) | `AspisWithdrawLayer1Statement25`, `AspisStage2Observed` |
| **M-F1-2** | `asq8_roundtrip_and_statement_fields` (Pool request → Verifier `decoded : R0P.Public M31Exact`, including cross-program codec agreement `Codecs.RequestCodecAgreement` / encoder-image agreement) | If Pool `AspisX2` encodes `req` to `dispatch.request_bytes`, and `AspisX1.stage2_owned` accepts `c` with `c.data = dispatch.request_bytes.slice` and `InputImage pub proof input`, and `SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded`, then `decoded` matches `req.public` on `variant`, `withdrawalAmount` (`pub.amount`), `fee_amount`, `nullifier`, `anchor`, `assetId`, `change`. Note: `AspisRefine.Payment.Codecs.RequestCodecAgreement` (`AspisPaymentCodecTypes.lean:174`, all-bytes equivalence of `AspisX2` and `AspisX1` request decoders) is OPEN on `main`; on the Pool-encoder image (`encode_X2 r = ok b → decode_X1 b = ok rv ∧ poolMap rv = r`), it is provable directly from `ContractNe` (`E2ERequestCodecBridge.lean` in Part 2). | **Real new proof** (pure Lean over `AspisX2`, `AspisX1`, `AspisSemanticPublicProjection`; zero new trust rows) | `AspisX2.Funs`, `AspisX1.Funs`, `AspisPoolRequestRoundtrip`, `AspisPaymentCodecTypes`, `AspisSemanticPublicProjection`, `R1SemanticPublicWireRoundTrip` |
| **M-F1-3** | `pool_campaign_soundness_join` (Unaided Soundness ∘ Pool Custody composition under class hypothesis) | Over a unified unaided `k`-transaction campaign (`Transactions13` + class hypothesis + `rustVerdict` feedback; no honest proofs), prove: (a) deterministic physical vault conservation, and (b) except with probability `≤ (Q + k)/2^100 + kappa(Q + 1111*k)` (and `≤ (Q + k)/2^100` via the kappa-absorption lemma), every debit in the observations is backed by an accepted proof whose public statement names that payout and by an extracted valid `w : Wspend` with `Rspend decoded w`. | **Definitional glue + new proof** (provable **NOW** on top of release objects for Native SOL, plus single-world bridge for SPL; SPL multi-oracle requires `SplHostParametricity`) | `AspisBlitzRustCleanFinal`, `AspisNativePhysicalSeq`, `AspisFeeSeq58`, `AspisWithdrawLayer1Statement25`, `AspisFeeL1Statement30`, `GSByteJointSpendExtractor`, `AspisSemanticPublicProjection` |
| **M-F1-4** | `native_sol_verifier_exposure` (Native SOL Layer-1 verifier clause) | Extend `AspisRefine.NativeSol.terminal_entrypoint_stages` (`AspisNativeEntrypoints.lean:351`) so it exposes `verify_terminal_v1` / `VerifierConclusion25` instead of discarding `rVer` at line 395. (Confirmed unproved on `main`; bypassed for Native SOL in Part 2 via `terminal_entrypoint_verify_call` directly over `process_pair_forest_terminal_with_host_v1`.) | Small new proof (pure Lean on `AspisX2`) | `AspisNativeEntrypoints`, `AspisNativePhysicalSeq`, `AspisWithdrawLayer1Statement25` |
| **M-F1-5** | `nullifier_marker_sequence_uniqueness` (Pool double-spend prevention across `ts`) | Prove across `Transactions13 ts before after`: (i) once `write_terminal_accounts_v1` writes a non-zero marker at `marker_addr(master, nf)`, no subsequent tx can zero/close/overwrite it; (ii) `plan_pair_forest_nullifier_marker_consumption_v1` rejects any non-zero marker; (iii) distinct canonical nullifiers map to distinct addresses except on a collision of the **224-bit truncated SHA-256** in `pack_pool_v1_pair_forest_marker_seed_v1` (`nullifier.rs:53-128`) or `create_with_seed` (adds `O((Q+k)^2 / 2^224)` to the bound!). Confirmed unproved on `main`: marker modules (`AspisStateMarkerAdmission` etc.) carry `"target not yet established"` in their module docs and are in no headline's closure. | **Real new proof + new collision term** | `AspisStateMarkerAdmission`, `AspisWithdrawPreparationFrontier20`, `AspisFeeSeq58`, `AspisX2.Funs` |
| **M-F1-6** | `checkpoint_tree_sequence_invariant` (Anchor-root & commitment-tree authenticity across `ts`) | Prove across `Transactions13 ts before after` (extending the threaded invariant beyond `Inv44` / `NativeVaultShape` to track lane trees and checkpoints): every `checkpoint.global_root` validated by `validate_pair_forest_request_accounts_v1` is the Poseidon2 super-root of the 8 lane trees at some prior state, and every leaf in those trees was inserted either by a deposit (`pool_v1_note_commitment` of `inputs.amount`) or by a verified spend (`result.verified_afterstate`). Confirmed unproved on `main`: no theorem says an accepted anchor root is an earlier root of the Pool's own trees. | **Real new proof + extended state model** | `AspisFeeSeq58`, `AspisX2.Funs`, `R0P.Semantics`, `SpendRelation` |
| **M-F1-7** | `utxo_conservation_from_poseidon2_cr` (No inflation / no double-spend) | Given M-F1-3, M-F1-5, M-F1-6, M-F1-9, plus explicit **Poseidon2 collision resistance** (`nodeCompress`, `noteCommitment`, `ownerKey` — note `ownerKey` CR is essential so one note cannot be spent under two `sk`s with two nullifiers!), prove `total_withdrawn + total_fees + sum(unspent_notes) ≤ total_deposited` except with probability `ε_sound + ε_marker_224 + ε_poseidon2_CR`. Note: under unbounded computation, Poseidon2 CR is false without a computational adversary restriction + **extractor runtime bound** (currently open!). | **New cryptographic assumption + extractor runtime proof + new combinatorial proof** | `SpendRelation`, `R0P.Semantics`, `GSByteJointSpendExtractor` |
| **M-F1-9** | `tx_class_exhaustiveness` (Class exhaustiveness for arbitrary committed Solana transactions) | Prove that **every** committed Solana transaction `t : ObservedTransaction13` that can change the vault account falls into one of the analysed classes (`TxClassFee58 pool token key initial t rss` for SPL; `NativeObservedTxClass program_id vaultKey rentMin t dep wit` for Native SOL), discharging the class constructors' premises (`frozenRefuses49`, `tag12Packs47`, `Raw6`, `PoolRules45`, `FeeAntecedent19w`, `rowE`, or the native `hEntry`/`hCall`/`hAfter` premises). **Tree search on `main`**: NO such transaction-level exhaustiveness theorem exists. The closest fragments are `AspisStateDispatcherLogs5.lean:108` (`dispatchTrace5_simulation`, marked `"Status: target not yet established"`, mapping `dispatch_pool_instruction_v1` to the 4 magics `AS8I`/`AS8C`/`AS8D`/`ASQ8` + `InvalidInstructionData`), `AspisVaultNestedResult15.lean:18` (nested `process_instruction` fails), and `AspisNativePhysicalSeq.lean:403` (`pool_initialize_dichotomy`, covering `initialize` only). None covers arbitrary `ObservedTransaction13` against `TxClassFee58` or `NativeObservedTxClass`. | **Real new proof + runtime-dispatch model** (major) | `AspisFeeSeq58`, `AspisNativePhysicalSeq`, `AspisStateDispatcherLogs5`, `AspisVaultNestedResult15` |

*(Note: formerly `M-F1-8`, withdrawal destination/pool/deployment binding through the transcript, is moved below under **F2** as `M-F2-7`, because `SpendRelation.Rspend` does not constrain `pool`, `deployment_domain`, or `destination` — they are bound only through the transcript, which is a theft/redirect property rather than an inflation property.)*

---

### 2. Target F2 (Redirect Resistance in the End-to-End Experiment)

#### Lean-Shaped Statement

```lean
-- Desired E2E F2 Theorem (schematic):
theorem e2e_redirect_resistance
    (pool token vaultKey verifierProg : Pubkey)
    (stdProver : ProverStdRows) (stdVerifier : VerifierStdRows6) (stdPool : PoolCustodyRows)
    (cpiRow : RuntimeCpiVerifierRow verifierProg)
    (honestGen : AdaptiveHonestWalletPolicy) -- honest users spend live on-chain notes
    (A : E2EAdversary) (b : HonestCall.Budget) ... :
    Pr [∃ tx ∈ committedPoolTerminals A,
      tx.statement ∉ honestAuthorisedStatements ∧
      ∃ u ∈ honestAuthorisedStatements, tx.nullifier = u.nullifier]
      ≤ ((b.work + b.submissions + b.calls : ℚ) / 2^100) + ε_WH(b, honestGen) + ε_enc(A)
```

#### Paper Derivation & Concrete Missing Pieces for F2

`redirect_resistance_wallet7_contract` (`AspisRRPageOut3Contract.lean:79`) ALREADY joins the translated browser prover (`Fwallet` built on `WrapD`'s `emittedWrapDCall` + `stStore`, the SAME emitted `WrapD` function as the privacy chain) with the translated Rust verifier (`AspisX1` / `rustVerdict`)! Any end-to-end F2 theorem built on it inherits all five scope limits recorded in `history/audits/redirect-page-4/RR-HOSTILE-AUDIT-4-RECORD.md` (opaque errors with visible attempt index; pre-draw non-adaptive faults and upload split; witness term at budget `work + 1526 * calls`; `1 ≤ calls`; retained `WalletStoreContractLive`, `hseen0 ≤ 2^80`, allocation rows, and ~25 prover library rows). What stands between it and E2E F2:

| ID | Missing Piece | Precise Statement | Kind | Existing Modules Used |
|---|---|---|---|---|
| **M-F2-1** | `pool_to_rr_cpi_bridge` | Connect a committed Pool terminal transaction (`AspisX2`) back to an accepted `rustVerdict` submission (`AspisX1`) with matching nullifier and statement (reusing `M-F1-1` + `M-F1-2`). | Definitional glue + reuse of M-F1-1, M-F1-2 | `AspisRRPageOut3Contract`, `AspisWithdrawLayer1Statement25`, `M-F1-1`, `M-F1-2` |
| **M-F2-2** | `adaptive_honest_schedule` (Dynamic on-chain honest spends vs fixed / pre-drawn `schedule`) | Today `redirect_resistance_wallet7_contract` requires a **pre-fixed** list `schedule` of `CompiledPayment`s (fixed anchor roots, fixed witnesses, distinct public inputs); its `_averaged_public_aux` variant (`AspisRRPageOut3Final7.lean:1331`) allows randomly drawn honest payments with the attacker's strategy depending only on public details, which is still non-adaptive. In the real system, honest users construct spends adaptively against evolving on-chain checkpoints and received notes. | **New model + real new proof** (major) | `AspisRRPageOut3Contract`, `AspisRRPageOut3Final7`, `ManySpend.MultiTable` |
| **M-F2-3** | `extractor_runtime_and_wh_bound` (`ε_WH` numeric bound) | Prove an explicit time/gate bound for `witnessAdversaryFirst` + `extFast` (at shifted budget `work + 1526 * calls`, including the Guruswami-Sudan decoder `interp`, currently an abstract oracle with `InterpOK`), so that `ε_WH` reduces to standard Poseidon2 nullifier one-wayness for feasible adversaries (`ONE-TRANSACTION-GAME.md` §12.10, README §"Bounding running times"). | **Real new proof + computational model** (major) | `AspisWX*`, `AspisRRPageOut3Contract` |
| **M-F2-4** | `rr_concrete_exhibit` (Non-vacuity for redirect resistance) | Exhibit a concrete payment list satisfying every hypothesis of `redirect_resistance_wallet7_contract` (missing from this release, `PIN-RECORD.md:148`). | Real new proof | `AspisRRPageOut3Contract`, `Rel2Exhibit` |
| **M-F2-6** | `note_encryption_in_e2e` (Encrypted notes outside Lean) | In the real system, each spend also publishes X-Wing + ChaCha20-Poly1305 ciphertexts of output notes (verified by `require_delivery_carrier_v1`). A full E2E redirect/theft theorem must account for ciphertext leakage (`ε_enc`) or prove that `salt` leakage does not help invert `nullifierHash(sk, salt)` (which still hides `sk`, though change-note encryption must not leak `sk`). | **New model + cryptographic assumption** | `AspisDeliveryCarrierCheck26` |
| **M-F2-7** *(moved from F1: formerly M-F1-8)* | `payout_bound_rust_discharge` (Withdrawal destination, pool & deployment binding through transcript) | `SpendRelation.Rspend` does not constrain `pool`, `deployment_domain`, or `destination` — they are bound only through the Fiat-Shamir transcript (`ONE-TRANSACTION-GAME.md` §1.2a), so altering them while keeping a note's witness is a theft/redirect property (F2), not an inflation property (F1). Prove via `M-F1-2` + `withdraw_layer1_25` that the paid account `a 13` equals `pub.destination_token_account` in the **same** `request` whose bytes seeded the verifier transcript (discharging `AspisPayoutModel`'s open `p1, e1, e1d, p2, p3` directly on `AspisX2` + `AspisX1`). | **Real new proof** (largely unlocked by M-F1-2) | `AspisPayoutModel`, `AspisWithdrawLayer1Statement25`, `AspisFeeL1Statement30`, `M-F1-2` |

*(Note: a former item `M-F2-5` claiming `Fwallet` called `ProverAspis` directly rather than `WrapD` was removed after code verification: `Fwallet` in `AspisRRPageOut3Call.lean:164` calls `emittedWrapDCallStep → PTOP.R2L.WrapDCore.emittedWrapDCall`, the same emitted `WrapD` function used by the privacy chain.)*

---

### 3. Target F3 (Privacy in the End-to-End Experiment)

#### Lean-Shaped Statement

```lean
-- Desired E2E F3 Theorem (schematic):
theorem e2e_privacy
    (stdProver : ProverStdRows) (stdVerifier : VerifierStdRows6) (stdPool : PoolCustodyRows)
    (U_adaptive : AdaptiveHonestPaymentStream) (A : E2EAdversary) (q k n p : Nat) ... :
    distributionDistance
      (Pr[A^{RealPage(WrapD), RealPool(AspisX2), RealVerifier(AspisX1), RealEnc(XWing)} = 1])
      (Pr[A^{SimPage(pubOnly), RealPool(AspisX2), RealVerifier(AspisX1), SimEnc(0)} = 1])
      ≤ ((q + k + n + p : ℕ) : ℚ) / 2^100 + ε_verifier_bridge(q, k) + ε_XWing_INDCCA(A) + ε_ChaCha(A)
```

#### Paper Derivation & Concrete Missing Pieces for F3

| ID | Missing Piece | Precise Statement | Kind | Existing Modules Used |
|---|---|---|---|---|
| **M-F3-1** | `privacy_rust_verifier_and_pool_oracle` | Replace the **model** verifier `D` inside `Rel2RelBrowser.privacy_browser_page_release`'s `.submit` oracle with the translated **Rust** verifier `AspisX1` (`rustVerdict`) + Pool (`AspisX2`), using the verifier refinement coupling (adds `≤ kappa(Q_tot)` collision mass, as in `AspisBlitzRustCleanFinal`). | **Real new proof** | `Rel2RelBrowser`, `AspisBlitzRustConvW5`, `AspisX2` |
| **M-F3-2** | `privacy_adaptive_honest_payments` | Lift `privacy_browser_page_release` from a pre-fixed list `U` of pairwise-distinct payments to adaptively chosen honest payments whose anchor roots and notes depend on prior on-chain transactions. | **New model + real new proof** (major) | `Rel2RelBrowser`, `ManySpend` |
| **M-F3-3** | `pq_note_ciphertext_indistinguishability` | Model and reduce the v2 delivery carrier ciphertexts (`crates/aspis-pq-notes`: X-Wing = X25519 + ML-KEM-768 + ChaCha20-Poly1305) to IND-CCA / AEAD security; today encrypted notes are completely outside Lean (only the Pool's SHA-256 digest check `require_delivery_carrier_v1` is proved). | **New model + cryptographic assumption** | `AspisDeliveryCarrierCheck26` |
| **M-F3-4** | `privacy_redirect_single_env` | Rename duplicate constant `ManySpend.MultiStartPrivacy.privacy_starts` between `WireMultiStartPrivacy` and `MultiStartPrivacy` (`PIN-RECORD.md:149`) so Privacy (`Rel2RelBrowser`) and Redirect (`AspisRRPageOut3Contract`) can be imported into one Lean environment (scheduled for next pin; outside our read-only scope here). | Build/namespace hygiene (blocked on frozen selection) | `WireMultiStartPrivacy`, `MultiStartPrivacy` |

---

### 4. Cross-Cutting Gap: Translated Rust vs Deployed Binaries & Environment

Applies equally to F1, F2, and F3:
- **SBF compilation & Solana VM (`G-SBF`)**: Charon + Aeneas translate MIR of Rust sources (`AspisX1`, `AspisX2`), not `solana-cargo-build-sbf` LLVM/sBPF machine code (`aspis_r1_cost_probe_program.so`, `aspis_pool.so`). Soundness of Charon, Aeneas, `rustc`/LLVM sBPF backend, and Agave/Solana runtime is outside Lean.
- **Browser Wasm & JS/OPFS glue (`G-WASM`)**: `WrapD` + `ProverAspis` translate 32-bit Rust, not `wasm-bindgen` output (`demo_solflare_browser_bg.wasm`) or `rpc_bridge.js` OPFS/network code.
- **Registry & Upload programs (`G-REG-UP`)**: `aspis_registry.so` and `aspis_upload.so` are not translated; registry immutability/entry correctness is checked by account decoders inside `AspisX1`/`AspisX2`, while upload buffer contents are unconstrained adversarial input.
- **Side channels (`G-SIDE`)**: Timing, network metadata (relayer sees IP and timing), and browser memory/storage side channels are outside the Lean model.

---

## (e) Ranked Plan, Exact Composed Bound, and What NOT to Claim

### Ranked Plan

1. **Rank 1 (PROVABLE NOW — Part 2 target): First Join (`native_debits_backed_unaided`) — Unaided Verifier Soundness (`AspisX1`) Composed with Native SOL Pool Custody (`AspisX2`) under the Class Hypothesis (+ Single-World SPL Bridge)**
   - **What it proves**: For a campaign of `k` transactions (`1 ≤ k`, adversary own hash-query budget `Q`) by an **unaided adversary** (no honest-prover oracle and no honest users' proofs), in which every transaction that touches the vault is in one of the analysed classes (`OracleNativeTxClass`, embedding into `NativeObservedTxClass`) and is aligned with the verifier campaign as `NativeCampaignAligned` states:
     1. **Deterministic Physical Lamport Conservation**: `NativeVaultShape`, `rentMin ≤ lamports`, and additive lamport conservation hold on every run.
     2. **Witness-Backed Debits**: Except with probability at most `((Q : ℚ) + (k : ℚ)) / 2^100` (via the new kappa-absorption lemma `rust_campaign_soundness_strict_d4`, and also stated in the unabsorbed form `((Q : ℚ) + (k : ℚ)) / 2^100 + 6 * (Q + 1111 * k)^2 / 2^256`), every debit in the observations is backed by an accepted proof whose public statement names that payout and by an extracted valid spend witness `w : Wspend` (`SpendRelation.Rspend decoded w`).
     3. **What it does NOT prove**: It does NOT conclude "funds are safe", "no theft", or "no double spend": without `M-F1-5`, `M-F1-6`, and `M-F1-9`, the same note can back two debits, a debit can be proved against a root that was never the Pool's, an attacker could submit a transaction outside the analysed classes, and honest proofs are not present in the unaided game.
   - **Cost**: 4–5 small Lean modules under `proofs/end-to-end/`, zero edits to existing modules, importing directly from the sealed 9,881-module release environment.

2. **Rank 2 (Small follow-on, ~1–2 days): Multi-Oracle SPL Campaign Join (`SplHostParametricity`)**
   - Refactor `WithdrawAntecedent18` / `FeeAntecedent19` / `TxClassFee58` from `process_pair_forest_terminal_v1` to `process_pair_forest_terminal_with_host_v1` (lifting the single-world SPL bridge in `E2ESplCustodyBridge.lean` to multi-oracle campaigns).

3. **Rank 3 (Medium, ~1–2 weeks): Pool Sequence Double-Spend, Tree-State Invariants, and Class Exhaustiveness (`M-F1-5`, `M-F1-6`, `M-F1-9`)**
   - Prove nullifier-marker persistence/uniqueness (carrying the explicit 224-bit marker-seed SHA-256 collision term `O((Q+k)^2 / 2^224)`), checkpoint/lane commitment-tree authenticity across `Transactions13`, and class exhaustiveness for arbitrary committed transactions.

4. **Rank 4 (Medium, ~1 week): Redirect Resistance + Pool CPI + Exhibit + Payout Binding (`M-F2-1`, `M-F2-4`, `M-F2-7`)**
   - Connect `redirect_resistance_wallet7_contract` to Pool settlement via `M-F1-1`/`M-F1-2`, discharge withdrawal destination/pool/deployment binding (`M-F2-7`), and build the two-payment exhibit (`M-F2-4`).

5. **Rank 5 (Hard, multi-week research): Full UTXO Conservation + Computational Reductions + Adaptive Honest Users + Encrypted Notes (`M-F1-7`, `M-F2-2`, `M-F2-3`, `M-F3-1`–`M-F3-3`)**
   - Extractor running-time bound, Poseidon2 CR / one-wayness assumptions, adaptive honest payment schedules, Rust-verifier oracle inside privacy, and X-Wing / ChaCha20-Poly1305 note-ciphertext modelling.

### Exact Bound Derivation for the First Join (Term by Term)

Starting from `AspisBlitzRustClean.rust_campaign_soundness_final` and `rust_campaign_soundness_split_filter3_clean` (`AspisBlitzRustCleanFinal.lean:198-255`) for `1 ≤ k` and `Q` adversary own SHA-256 queries (excluding verifier reads):

1. **Model campaign soundness (`AspisRR.RoundKSC5.campaign_bound_final`)**: for `Q, k ≤ 2^100`, at most `(0.03·Q + 0.152·k + 0.1) / 2^100`, derived from:
   - SHA-256 transcript/Merkle collisions (`campaign_count_final`): `12 · (Q + (k+1)·1111)^2 / 2^256`,
   - Per-query bad challenge starts: `Q · capMax` (`capMax ≤ 0.9063 / 2^105`),
   - Per-submission verifier challenge starts: `k · verifierCharge40` (`verifierCharge40 ≤ 0.15068 / 2^100`),
   - Extractor bank abort: `k / 2^126`.
2. **Rust-to-Model coupling (`rust_campaign_soundness_split_filter3_clean`)**: adds:
   - Circle-coincidence hit bound: `Q · capMax + k · verifierCharge40 ≤ (0.03·Q + 0.151·k) / 2^100`,
   - Prefix collision bound: `kappa(Q + 1111·k) = 6 · (Q + 1111·k)^2 / 2^256`.
3. **Unabsorbed bound (as stated by `rust_campaign_soundness_final` on `main`, valid for ALL `Q : ℕ`, `1 ≤ k`)**:
   $$\varepsilon_{\text{unabsorbed}}(Q, k) = \frac{Q + k}{2^{100}} + \frac{6 \cdot (Q + 1111 \cdot k)^2}{2^{256}}.$$
4. **Absorbed bound (proved as a new named lemma `rust_campaign_soundness_strict_d4` in Part 2, valid for ALL `Q : ℕ`, `1 ≤ k`)**:
   - Case `Q + k ≥ 2^100`: `rustCampaignMass ≤ 1 ≤ (Q + k) / 2^100`.
   - Case `Q + k < 2^100`: `Q, k ≤ 2^100`, so `kappa(Q + 1111·k) ≤ ((1/1000)·Q + (1/1000)·k) / 2^100` (since `6 · 1112 · 1111 · 1000 ≤ 2^56`), and `(0.061·Q + 0.304·k + 0.1) / 2^100 ≤ (Q + k) / 2^100` for `1 ≤ k`.
   $$\varepsilon_{\text{absorbed}}(Q, k) = \frac{Q + k}{2^{100}}.$$
   Note: On `main`, only the unabsorbed form was previously proved; in Part 2 we prove and report both forms explicitly. Do NOT describe either form as "100-bit security for real payments" (since the game is unaided, conditional on the class hypothesis, and omits `M-F1-5`, `M-F1-6`, `M-F1-7`, `M-F1-9`).

### What NOT to Claim

1. **Do NOT claim "funds are safe", "no theft", "no double spend", or "no inflation"**: Soundness ∘ Custody under the class hypothesis proves only physical vault conservation and that every debit in the observations is backed by an accepted proof whose public statement names that payout and by an extracted valid `Rspend` witness — for an **unaided** adversary with no honest proofs. Without `M-F1-5`, `M-F1-6`, and `M-F1-9`, the same note can back two debits, a debit can be proved against a root that was never the Pool's, and a transaction outside the classes could touch the vault.
2. **Do NOT claim "100-bit" security for real payments**: Quote the exact numerical bound `(Q + k)/2^100` (absorbed) and `(Q + k)/2^100 + 6*(Q + 1111*k)^2/2^256` (unabsorbed), together with the unaided adversary model and all retained hypotheses.
3. **Do NOT claim security against Poseidon2 attacks or unbounded local computation**: Poseidon2 collision resistance and nullifier one-wayness are unmodeled outside the SHA-256 ROM, and the extractor running time is unproved.
4. **Do NOT claim end-to-end privacy or redirect resistance for adaptive on-chain users**: Both privacy and redirect theorems assume pre-fixed (or non-adaptively drawn) payment lists, exclude X-Wing/ChaCha20-Poly1305 ciphertext security, redirect inherits all five scope limits from `RR-HOSTILE-AUDIT-4-RECORD.md` and carries an unquantified `ε_WH` term, and `ONE-TRANSACTION-GAME.md` §12.13 notes redirect resistance against the contract remains not established.
5. **Do NOT claim completeness/availability in this release**: Completeness modules are excluded from `SELECTION-RELEASE-20261208.tsv`.
6. **Do NOT claim verification of deployed SBF ELFs, browser Wasm, Registry/Upload programs, or JS/OPFS glue**: All proofs are over the Charon+Aeneas Lean translations (`AspisX1`, `AspisX2`, `ProverAspis`, `WrapD`) plus explicit runtime/library rows.
