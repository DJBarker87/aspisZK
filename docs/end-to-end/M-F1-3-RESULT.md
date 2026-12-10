# End-to-End Funds Piece M-F1-3 (`pool_campaign_soundness_join`): Result Report (`gm-e2ef13`)

TARGET: pin of 9 December 2026 on `main` `f8885630f3c` (Rust `61f7a4126a5`, selection `build/proofs/selection/SELECTION-PIN-NEXT.tsv`, 10,207 modules, sealed objects at `OFFLOADS/pnland-ed79a5b0bb9/stage/objects`, environment in `OFFLOADS/pnland-ed79a5b0bb9/stage/ENVIRONMENT.txt`). Branch: `codex/e2e-f13-20261209` (merged `origin/main` `f8885630f3c` onto `archive/wip/e2e`).

---

## 1. Executive Summary (Exact Scope & Wording)

Proved, for an **unaided adversary** (sees no honest users' proofs and has no honest-prover oracle), over a unified `k`-transaction campaign (`1 ≤ k`, adversary own SHA-256 hash-query budget `Q` excluding the verifier's `≤ 1111` reads per submission) under the explicit class and alignment hypotheses, the two remaining verifier contract hypotheses (`ContractAny`, `ContractReserve`), and the carried-cell lamports contract (`PoolLamportsCarried` + per-tx `EntryLamportsBefore`):

1. **Native SOL (`E2ENativeDebitsJoin.lean` — multi-oracle random-oracle campaign join, PROVED)**:
   - **(a) Deterministic physical vault conservation**: on every oracle `H : Bytes → State`, `NativeVaultShape program_id (after H vaultKey)`, `rentMin ≤ (after H vaultKey).copied_lamports.val`, and `(before H vaultKey).copied_lamports.val + sumDeposited (deltas H) * 10^6 ≤ (after H vaultKey).copied_lamports.val + sumWithdrawn (deltas H) * 10^6`.
   - **(b) Witness-backed debits**: except with probability at most
     - `((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + 6 * ((Q + k * 1111 : ℕ) : ℚ) ^ 2 / (2 : ℚ) ^ 256` (`native_debits_backed_unaided_with_kappa`, unabsorbed via `AspisBlitzRustClean.rust_campaign_soundness_final`), AND
     - `((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100` (`native_debits_backed_unaided`, absorbing `kappa (Q + 1111 * k)` via `rust_campaign_soundness_strict_d4`),
     **every debit in the observations is backed by an accepted `AspisX1` proof whose public statement names that payout and by an extracted valid `w : Wspend` with `SpendRelation.Rspend decoded w`**, matching the Pool's debited note units (`amount`, `fee_amount`, or `amount + fee_amount`), integer conservation, nullifier, anchor root, asset id, and output/change commitments.
2. **SPL Token Pools (`E2ESplCustodyBridge.lean` — single-world sequence bridge PROVED; multi-oracle campaign GAP = `SplHostParametricity`)**:
   - **Single-world sequence headline (`spl_sequence_debits_backed_single_world`)**: over any SPL transaction sequence `ts` satisfying `Transactions13 ts before after` and `List.Forall₂ (TxClassFee58 pool token key initial) ts observations` in a fixed world `H` (`RuntimeSha256Value.digest H`, plus `invokeForReturnData`, `poolPubkeyEq`, `ContractAny`, `ContractReserve`):
     - **(a) Deterministic physical SPL vault conservation** (`SolvencyConclusion4 pool token key observations before after`), AND
     - **(b) Every debit in `observations` is backed by an accepted `AspisX1` proof** (`RunContext19`, `rustVerdict H c = true`, `EntryImage c (callerImage d c)`) whose public statement names that exact payout (`pub_pool.amount * unit`, plus `pub_pool.fee_amount * funit` for fee withdrawals), such that every extracted valid `w : Wspend` with `Rspend decoded w` matches `pub_pool`.
   - **Named remaining gap for SPL multi-oracle lifting**: `AspisE2E.NativeJoin.SplHostParametricity` (`E2ENativeDebitsJoin.lean:1834-1844`). Its verifier-call half is proved (`spl_host_parametricity_verifier_half`, `:1851`); what remains is refactoring `WithdrawAntecedent18`, `FeeAntecedent19`, and `TxClassFee58` on `main` from `process_pair_forest_terminal_v1` (fixed host) to `process_pair_forest_terminal_with_host_v1` (parametric host, instantiated at `oracleTerminalHost dc lc H`).
3. **Cross-program request codec (`E2ERequestCodecBridge.lean` — DISCHARGED, 3 standard axioms only)**:
   - On the 9 December pin, `request_pool_encode_verifier_decode` and `pool_encode_verifier_decode_eq` hold with **ZERO contract hypotheses** and depend ONLY on `[propext, Classical.choice, Quot.sound]`.
4. **Two Over-Quantification Bugs Caught and Fixed (Binding `ds-inv` Lesson)**:
   - Applying the lesson from `archive/codex/ds-inv-20261208` (`REVIEW-gm-rvdsinv4.md`, `DS-RESULT.md` fifth pass) and constructing active-debit non-vacuity exhibits uncovered **two** over-quantification defects inherited from `AspisNativePhysicalSeq.NativeObservedTxClass`:
     1. **Single-snapshot `hBeforeSync`**: `∀ acc lam, AccountInfo.impl.lamports acc = .ok lam → (t.1.before acc.key).copied_lamports = lam` quantified over all `AccountInfo` against a single state `t.1.before`, making two withdrawals at different vault balances logically inconsistent (formally proved in `old_hBeforeSync_inconsistent_two_balances`, `E2ENativeDebitsJoin.lean:456`). Replaced by ONE global `PoolLamportsCarried cellLamports` + per-transaction `EntryLamportsBefore cellLamports accounts t.1.before` (matching adopted `PoolBorrowCarried` + `EntryLamports`; consistency across changing balances formally proved in `carried_lamports_changing_balance_consistent`, `:478`).
     2. **Unconstrained `layout` in `hAfter`**: quantifying `hAfter` over arbitrary `layout : PairForestSpendLayoutV1` forced `accounts[i].key = vaultKey` for every `i < accounts.length - 1`. Fixed in `OracleNativeTxClass` by conditioning `hAfter` on the transaction's actual `load_terminal_inputs_v1` and `prepare_terminal_marker_v1` outputs (uniquely pinning `layout`, `wplan`, `fplan`, `vault_account`, `dest_account`, `payout_account`).
5. **Non-Vacuity (`E2EAudit.lean` — YES for both Native SOL and SPL)**:
   - `native_debits_campaign_nonvacuous_k2` (`:66`): unconditional structural `k = 2, Q = 0` campaign (`outsideDonation` + `failedTx`, zero SDK return equations).
   - `native_debits_backed_unaided_active_nonvacuous` (`:171`): **active-debit two-balance `k = 2, Q = 0` campaign** executing two consecutive committed `nativeWithdraw` steps across two distinct vault balances (`5,890,880 → 3,890,880 → 2,890,880`, `sumWithdrawn (deltas H_0) = 3 > 0`, `rustVerdict H_0 c1 = true ∧ rustVerdict H_0 c2 = true`), directly instantiating both `native_debits_backed_unaided` and `native_debits_backed_unaided_with_kappa` (relative to explicit SDK/entrypoint return equations for the two terminal calls at `H_0`, stated explicitly in the theorem signature).
   - `spl_sequence_debits_backed_single_world_nonvacuous` (`:433`): **active-debit SPL single-world sequence** (`ts = [tx]`, `0 < debits16 pool token (a 12).key rss.flatten`, `rustVerdict H c = true`, right disjunct of `SplTxDebitsBackedSingleWorld`), directly instantiating `spl_sequence_debits_backed_single_world` (relative to a concrete `WitnessRoot22` withdrawal antecedent and single-world runtime/CPI rows, stated explicitly).

**Mandatory scope warning (what is NOT proved)**: This job does **NOT** prove "funds are safe", "no theft", "no double spend", or "no inflation". Without `M-F1-5` (nullifier-marker uniqueness across transactions), `M-F1-6` (checkpoint/lane commitment-tree authenticity across transactions), `M-F1-7` (global UTXO conservation + Poseidon2 collision resistance + extractor running time), and `M-F1-9` (class exhaustiveness for arbitrary committed transactions), the same note can back two debits, a debit can be proved against a root that was never the Pool's, a transaction outside the analysed classes could touch the vault, and the adversary here is strictly **unaided** (sees no honest proofs; honest-proof redirect is F2, privacy is F3, completeness is F4).

---

## 2. Exact Bound Derivation (All Terms Shown)

Starting from `AspisBlitzRustClean.rust_campaign_soundness_split_filter3_clean` and `AspisBlitzRustClean.rust_campaign_soundness_final` (`proofs/soundness/rust-verifier/src/AspisBlitzRustCleanFinal.lean:26-40,194-204`) for `k : ℕ` (`1 ≤ k`) and `Q : ℕ` (`ownReads ≤ Q`, excluding the verifier's own `≤ 1111` reads per submission):

1. **Model campaign soundness (`AspisRR.RoundKSC5.campaign_bound_final`)**, for `Q ≤ 2^100`, `k ≤ 2^100`:
   $$\text{nodeCampaignWin} \le \frac{\frac{3}{100} Q + \frac{152}{1000} k + \frac{1}{10}}{2^{100}}$$
   (combining transcript/Merkle collisions $12(Q + (k+1)\cdot 1111)^2/2^{256}$, per-query starts $Q \cdot \text{capMax}$, verifier starts $k \cdot \text{verifierCharge40}$, and extractor bank abort $k/2^{126}$).
2. **Rust-to-Model coupling (`rust_campaign_soundness_split_filter3_clean`)** adds:
   - $Q \cdot \text{capMax} \le Q \cdot \frac{9063}{10000 \cdot 2^{105}} \le Q \cdot \frac{3/100}{2^{100}}$,
   - $k \cdot \text{verifierCharge40} \le k \cdot \frac{151/1000}{2^{100}}$,
   - $\kappa(Q + 1111 k) = \frac{6 \cdot (Q + 1111 k)^2}{256^{32}} = \frac{6 \cdot (Q + 1111 k)^2}{2^{256}}$.
3. **Unabsorbed bound (`native_debits_backed_unaided_with_kappa`, valid for ALL `Q : ℕ`, `1 ≤ k`)**:
   $$\varepsilon_{\text{unabsorbed}}(Q, k) = \frac{Q + k}{2^{100}} + \frac{6 \cdot (Q + 1111 \cdot k)^2}{2^{256}}.$$
4. **Absorbed bound (`rust_campaign_soundness_strict_d4` → `native_debits_backed_unaided`, valid for ALL `Q : ℕ`, `1 ≤ k`)**:
   - If $Q + k \ge 2^{100}$: $\text{rustCampaignMass} \le 1 \le \frac{Q + k}{2^{100}}$.
   - If $Q + k < 2^{100}$: then $Q \le 2^{100}$, $k \le 2^{100}$, $Q + 1111 k \le 1112 \cdot 2^{100}$, and since $6 \cdot 1112 \cdot 1111 \cdot 1000 = 7{,}412{,}592{,}000 \le 2^{56} = 72{,}057{,}594{,}037{,}927{,}936$,
     $$\kappa(Q + 1111 k) \le \frac{\frac{1}{1000} Q + \frac{1}{1000} k}{2^{100}},$$
     hence
     $$\text{rustCampaignMass} \le \frac{\frac{61}{1000} Q + \frac{304}{1000} k + \frac{1}{10}}{2^{100}} \le \frac{Q + k}{2^{100}} \quad (\text{using } 1 \le k).$$
   $$\varepsilon_{\text{absorbed}}(Q, k) = \frac{Q + k}{2^{100}}.$$
   Zero-query single-attempt check (`Q = 0, k = 1`): $\varepsilon_{\text{absorbed}}(0, 1) = 2^{-100}$, $\varepsilon_{\text{unabsorbed}}(0, 1) = 2^{-100} + 6 \cdot 1111^2 / 2^{256}$.

---

## 3. Verbatim Headline Statements

### 3.1 Cross-Program Request Codec Bridge (`proofs/end-to-end/E2ERequestCodecBridge.lean:512-519,606-615`)

```lean
theorem request_pool_encode_verifier_decode
    (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (b : Array U8 388#usize)
    (h : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 r =
      .ok (.Ok b)) :
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
      (Array.to_slice b) = .ok (.Ok (verPoolV1PairForestTerminalRequestV1 r))

theorem pool_encode_verifier_decode_eq
    (r : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (b : Array U8 388#usize) (s : Slice U8)
    (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (hEnc : AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 r =
      .ok (.Ok b))
    (hs : s.val = b.val)
    (hDec : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 s =
      .ok (.Ok rv)) :
    poolPoolV1PairForestTerminalRequestV1 rv = r
```

### 3.2 Absorbed-Kappa Verifier Soundness (`proofs/end-to-end/E2EVerifierSoundness.lean:124-133`)

```lean
theorem rust_campaign_soundness_strict_d4
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (g : Bytes → State) :
    AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100
```

### 3.3 Native SOL Unaided Campaign Join — Absorbed Bound (`proofs/end-to-end/E2ENativeDebitsJoin.lean:1750-1774`)

```lean
theorem native_debits_backed_unaided
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells) (cellLamports : AspisX2.PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (deltas : (Bytes → State) → List (Nat × Nat))
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, NativeCampaignAligned dc lc cellLamports H program_id vaultKey rentMin
      (ts H) (deltas H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    (∀ H,
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
    e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100
```

### 3.4 Native SOL Unaided Campaign Join — Unabsorbed Bound with `kappa` (`proofs/end-to-end/E2ENativeDebitsJoin.lean:1785-1809`)

```lean
theorem native_debits_backed_unaided_with_kappa
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells) (cellLamports : AspisX2.PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (deltas : (Bytes → State) → List (Nat × Nat))
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, NativeCampaignAligned dc lc cellLamports H program_id vaultKey rentMin
      (ts H) (deltas H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    (∀ H,
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
    e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111)
```

### 3.5 Carried-Cell Repair Proof & Contrast (`proofs/end-to-end/E2ENativeDebitsJoin.lean:437-493`)

```lean
def PoolLamportsCarried (cellLamports : AspisX2.PoolCellLamports) : Prop :=
  ∀ (acc : AspisX2.solana_account_info.AccountInfo) (lam : U64),
    AspisX2.solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
    lam = cellLamports acc.lamports

def EntryLamportsBefore (cellLamports : AspisX2.PoolCellLamports)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (before : AspisX2.PhysicalAccountState) : Prop :=
  ∀ i acc, Slice.index_usize accounts i = .ok acc →
    cellLamports acc.lamports = (before acc.key).copied_lamports

theorem old_hBeforeSync_inconsistent_two_balances
    (acc1 : AspisX2.solana_account_info.AccountInfo)
    (b1 b2 : U64) (hne : b1 ≠ b2)
    (hLam1 : AspisX2.solana_account_info.AccountInfo.impl.lamports acc1 = .ok b1)
    (before1 before2 : AspisX2.PhysicalAccountState)
    (_hb1 : (before1 acc1.key).copied_lamports = b1)
    (hb2 : (before2 acc1.key).copied_lamports = b2) :
    ¬ ((∀ (acc : AspisX2.solana_account_info.AccountInfo) (lam : U64),
          AspisX2.solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
          (before1 acc.key).copied_lamports = lam) ∧
       (∀ (acc : AspisX2.solana_account_info.AccountInfo) (lam : U64),
          AspisX2.solana_account_info.AccountInfo.impl.lamports acc = .ok lam →
          (before2 acc.key).copied_lamports = lam))

theorem carried_lamports_changing_balance_consistent
    (cellLamports : AspisX2.PoolCellLamports)
    (acc1 acc2 : AspisX2.solana_account_info.AccountInfo)
    (b1 b2 : U64) (hne : b1 ≠ b2)
    (_hKey : acc1.key = acc2.key)
    (hC1 : cellLamports acc1.lamports = b1)
    (hC2 : cellLamports acc2.lamports = b2)
    (emptyVec : alloc.vec.Vec U8) (owner : solana_pubkey.Pubkey) :
    ∃ (before1 before2 : AspisX2.PhysicalAccountState),
      (before1 acc1.key).copied_lamports ≠ (before2 acc1.key).copied_lamports ∧
      EntryLamportsBefore cellLamports (Array.to_slice (Array.make 1#usize [acc1])) before1 ∧
      EntryLamportsBefore cellLamports (Array.to_slice (Array.make 1#usize [acc2])) before2
```

### 3.6 SPL Single-World Sequence Debits-Backed Headline (`proofs/end-to-end/E2ESplCustodyBridge.lean:791-813`)

```lean
theorem spl_sequence_debits_backed_single_world
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (response : AspisX2.InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : AspisX2.account_write.AccountCopyV1)
    (ts : List ObservedTransaction13)
    (observations : Observations1)
    (before after : AspisX2.PhysicalAccountState)
    (init : Initial11 token mint pda initial)
    (start : before key = initial)
    (thread : Transactions13 ts before after)
    (classes : List.Forall₂ (TxClassFee58 pool token key initial) ts observations) :
    SolvencyConclusion4 pool token key observations before after ∧
    List.Forall₂ (fun _ rss => SplTxDebitsBackedSingleWorld d dc lc H pool token key rss)
      ts observations
```

### 3.7 Named Remaining Gap for Multi-Oracle SPL (`proofs/end-to-end/E2ENativeDebitsJoin.lean:1834-1851`)

```lean
def SplHostParametricity : Prop :=
  ∀ (dc : DataCells) (lc : LamportCells) (H : Bytes → State)
    (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → AspisX2.solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : AspisX2.processor.SolanaPoolCpiRuntimeV1),
    AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      (oracleTerminalHost dc lc H) pool (AspisRefine.BorrowFix18.Entry18 a) data slot rent runtime () =
      .ok (.Ok (), runtimeOut, ()) →
    ∃ c : EntryContext,
      OracleTerminalVerifierCall H pool (AspisRefine.BorrowFix18.Entry18 a) data c

theorem spl_host_parametricity_verifier_half : SplHostParametricity
```

### 3.8 Non-Vacuity Theorems (`proofs/end-to-end/E2EAudit.lean:66-92,171-255,433-507`)

#### (a) Unconditional Native SOL Structural Non-Vacuity (`E2EAudit.lean:66-92`)

```lean
theorem native_debits_campaign_nonvacuous_k2
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells) (cellLamports : AspisX2.PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (program_id vaultKey : solana_pubkey.Pubkey)
    (emptyVec : alloc.vec.Vec U8) (hEmpty : emptyVec.deref.val = [])
    (c0 : EntryContext)
    (g : Bytes → State) :
    let s0 : AspisX2.PhysicalAccountState := fun _ =>
      { copied_owner := program_id, copied_lamports := 890880#u64, copied_data := emptyVec }
    let s1 : AspisX2.PhysicalAccountState := fun _ =>
      { copied_owner := program_id, copied_lamports := 5890880#u64, copied_data := emptyVec }
    let adv : Adversary Bytes State EntryContext := fun _ _ => .done c0
    (∀ _H : Bytes → State,
      NativeVaultShape program_id (s1 vaultKey) ∧
      890880 ≤ (s1 vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey [(0, 0), (0, 0)] s0 s1) ∧
    e2eNativeDebitsFailureMass D d program_id vaultKey 890880 adv 2
      (fun _ => [(0, 0), (0, 0)]) (fun _ => s0) (fun _ => s1) g ≤
      ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 ∧
    e2eNativeDebitsFailureMass D d program_id vaultKey 890880 adv 2
      (fun _ => [(0, 0), (0, 0)]) (fun _ => s0) (fun _ => s1) g ≤
      ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (0 + 2 * 1111)
```

#### (b) Active-Debit Two-Balance Native SOL Non-Vacuity (`E2EAudit.lean:171-255`)

```lean
theorem native_debits_backed_unaided_active_nonvacuous
    {R : Type} (inst : AspisX2.processor.PoolCpiRuntimeV1 R)
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract)
    (dc : DataCells) (lc : LamportCells) (cellLamports : AspisX2.PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (program_id vaultKey destKey : solana_pubkey.Pubkey)
    (hVaultNeDest : vaultKey ≠ destKey)
    (rent : AspisX2.solana_rent.Rent)
    (hRentEq : AspisX2.solana_rent.Rent.minimum_balance rent 0#usize = .ok 890880#u64)
    (emptyVec : alloc.vec.Vec U8) (hEmpty : emptyVec.deref.val = [])
    (H_0 : Bytes → State)
    (accounts1 : Slice AspisX2.solana_account_info.AccountInfo)
    (data1 : Slice U8) (slot1 : U64) (rt1 rt1Out : R)
    (hEntry1 : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      inst (oracleTerminalHost dc lc H_0) program_id accounts1 data1 slot1 rent rt1 () =
      .ok (.Ok (), rt1Out, ()))
    (hNative1 : ∀ inputs,
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts1 data1 = .ok (.Ok inputs) →
      AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hKind1 : ∀ inputs,
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts1 data1 = .ok (.Ok inputs) →
      (∃ pub, inputs.request.public = .Withdrawal pub ∧ pub.amount = 2#u32) ∧ inputs.has_fee = false)
    (hVaultKey1 : ∀ inputs layout ready_marker wplan created_len rt1Mid vault_acc dest_acc,
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts1 data1 = .ok (.Ok inputs) →
      AspisX2.pair_forest.prepare_terminal_marker_v1 inst program_id accounts1 inputs rent rt1 =
        .ok (.Ok (layout, ready_marker, some (.Native wplan), none, created_len), rt1Mid) →
      Slice.index_usize accounts1 layout.token_start = .ok vault_acc →
      Slice.index_usize accounts1 (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_acc →
      vault_acc.key = vaultKey ∧ dest_acc.key = destKey)
    (accounts2 : Slice AspisX2.solana_account_info.AccountInfo)
    (data2 : Slice U8) (slot2 : U64) (rt2 rt2Out : R)
    (hEntry2 : AspisX2.pair_forest.process_pair_forest_terminal_with_host_v1
      inst (oracleTerminalHost dc lc H_0) program_id accounts2 data2 slot2 rent rt2 () =
      .ok (.Ok (), rt2Out, ()))
    (hNative2 : ∀ inputs,
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts2 data2 = .ok (.Ok inputs) →
      AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok true)
    (hKind2 : ∀ inputs,
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts2 data2 = .ok (.Ok inputs) →
      (∃ pub, inputs.request.public = .Withdrawal pub ∧ pub.amount = 1#u32) ∧ inputs.has_fee = false)
    (hVaultKey2 : ∀ inputs layout ready_marker wplan created_len rt2Mid vault_acc dest_acc,
      AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts2 data2 = .ok (.Ok inputs) →
      AspisX2.pair_forest.prepare_terminal_marker_v1 inst program_id accounts2 inputs rent rt2 =
        .ok (.Ok (layout, ready_marker, some (.Native wplan), none, created_len), rt2Mid) →
      Slice.index_usize accounts2 layout.token_start = .ok vault_acc →
      Slice.index_usize accounts2 (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_acc →
      vault_acc.key = vaultKey ∧ dest_acc.key = destKey)
    (hEntryLam1 : EntryLamportsBefore cellLamports accounts1 (fun k =>
      if k = vaultKey then { copied_owner := program_id, copied_lamports := 5890880#u64, copied_data := emptyVec }
      else { copied_owner := program_id, copied_lamports := 1000000#u64, copied_data := emptyVec }))
    (hEntryLam2 : EntryLamportsBefore cellLamports accounts2 (fun k =>
      if k = vaultKey then { copied_owner := program_id, copied_lamports := 3890880#u64, copied_data := emptyVec }
      else if k = destKey then { copied_owner := program_id, copied_lamports := 3000000#u64, copied_data := emptyVec }
      else { copied_owner := program_id, copied_lamports := 1000000#u64, copied_data := emptyVec }))
    (g : Bytes → State) :
    ∃ (adv : Adversary Bytes State EntryContext)
      (c1 c2 : EntryContext)
      (ts : (Bytes → State) → List ObservedTransaction13)
      (deltas : (Bytes → State) → List (Nat × Nat))
      (before after : (Bytes → State) → AspisX2.PhysicalAccountState),
      deltas H_0 = [(0, 2), (0, 1)] ∧
      sumWithdrawn (deltas H_0) = 3 ∧
      (before H_0 vaultKey).copied_lamports.val = 5890880 ∧
      (after H_0 vaultKey).copied_lamports.val = 2890880 ∧
      rustVerdict H_0 c1 = true ∧
      rustVerdict H_0 c2 = true ∧
      (∀ H,
        NativeVaultShape program_id (after H vaultKey) ∧
        890880 ≤ (after H vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
      e2eNativeDebitsFailureMass D d program_id vaultKey 890880 adv 2 deltas before after g ≤
        ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 ∧
      e2eNativeDebitsFailureMass D d program_id vaultKey 890880 adv 2 deltas before after g ≤
        ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (0 + 2 * 1111)
```

#### (c) Active-Debit SPL Single-World Sequence Non-Vacuity (`E2EAudit.lean:433-507`)

```lean
theorem spl_sequence_debits_backed_single_world_nonvacuous
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (response : AspisX2.InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation (ConcreteVerifierAccepts dc lc) response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (H : Bytes → State)
    (runtime : AspisContracts.RuntimeSha256Value.digest H)
    (pool token system mint pda : solana_pubkey.Pubkey)
    (a : Fin 18 → AspisX2.solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : AspisX2.solana_rent.Rent)
    (rt : AspisX2.processor.SolanaPoolCpiRuntimeV1)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (rest : AspisX2.PhysicalAccountState)
    (dispatch : AspisX2.pair_forest_dispatch.PlannedPairForestDispatchV1)
    (plan : AspisX2.vault.LegacyWithdrawalTransferPlanV1)
    (verified : AspisX2.pair_forest.TerminalVerifiedV1)
    (marker : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
    (append : AspisX2.history.RootPageAppendOneV1)
    (v dstCopy : AspisX2.account_write.AccountCopyV1)
    (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
    (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6)
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token)
    (ant : WithdrawAntecedent18w pool token a wire slot rent rt rt cells lamports
      (WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v dstCopy)
      (AspisRefine.BorrowFix22.EntryInstruction22 pool a wire) 1#usize 1#usize 1)
    (trace : AspisRefine.Pool.VaultCons.Trace6.Raw6 writes exec
      (WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v dstCopy))
    (rules : PoolRules45 token pool
      (WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v dstCopy))
    (selected : dispatch.selected_verifier = (a 9).key)
    (planProgram : plan.instruction.program_id = token)
    (systemId : AspisX2.solana_sdk_ids.system_program.id = .ok system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    (fp : solana_pubkey.Pubkey) (prior : U64)
    (nonce : Option (solana_pubkey.Pubkey × alloc.vec.Vec U8))
    (nonceSystem : ∀ nk d', nonce = some (nk, d') →
      ((WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v dstCopy).pre nk).copied_owner
        = system)
    (init : Initial11 token mint pda
      ((TxOf42 (WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v dstCopy)
        (Preimage42 (WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v dstCopy).pre
          fp prior nonce)).1.before (a 12).key)) :
    let root := WitnessRoot22 pool a wire cells lamports rest dispatch plan verified marker append v dstCopy
    let tx := TxOf42 root (Preimage42 root.pre fp prior nonce)
    let rss := Rss42 token root
    SolvencyConclusion4 pool token (a 12).key [rss] tx.1.before tx.1.after ∧
    0 < debits16 pool token (a 12).key rss.flatten ∧
    ∃ (run : PaymentRun19) (c : EntryContext)
      (inputs : AspisX2.pair_forest.TerminalInputsV1)
      (pub_pool : AspisX2.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
      (unit : U64),
      run.program = pool ∧
      AspisX2.pair_forest.load_terminal_inputs_v1 run.program run.accounts run.data = .ok (.Ok inputs) ∧
      inputs.request.public = .Withdrawal pub_pool ∧
      RunContext19 dc lc run c ∧
      rustVerdict H c = true ∧
      EntryImage c (callerImage d c) ∧
      (debits16 pool token (a 12).key rss.flatten = pub_pool.amount.val * unit.val ∨
       ∃ funit : U64,
         debits16 pool token (a 12).key rss.flatten =
           pub_pool.amount.val * unit.val + pub_pool.fee_amount.val * funit.val) ∧
      (∀ (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend),
        SemanticPublicWire.parsePublic (callerImage d c).statement.pubBytes = some decoded →
        Rspend decoded w →
        ∃ p_v : AspisX1.aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1,
          AspisRefine.Payment.Codecs.poolPoolV1WithdrawalPublicV1 p_v = pub_pool ∧
          WithdrawalWitnessMatchesVerifierPublic p_v decoded w ∧
          w.outputValue.val = pub_pool.amount.val ∧
          decoded.fee_amount.val = pub_pool.fee_amount.val ∧
          w.inputValue.val = w.outputValue.val + w.changeValue.val + pub_pool.fee_amount.val)
```

---

## 4. Hypothesis Classification (Adopted / Open Named / Discharged)

### 4.1 Native SOL Join (`native_debits_backed_unaided`, `native_debits_backed_unaided_with_kappa`)

| Hypothesis | Status | Notes |
|---|---|---|
| `ContractNe`, `ContractMap`, `ContractUnwrap`, `ContractClone` | **Discharged** (removed on `main` `f8885630f3c`) | Removed by the 9 December pin; no longer appear in any E2E module. |
| `Codecs.RequestCodecAgreement` (call-path Pool-encoder image) | **Discharged** | Proved in `E2ERequestCodecBridge.pool_encode_verifier_decode_eq` (3 standard axioms only, ZERO contract premises). |
| `ContractAny : CoreIteratorAny.chunksExactU8` | **Adopted** | Adopted verifier stdlib row on `main`. |
| `ContractReserve : AllocatorABICompilerSourceToELF.tryReserveExact` | **Adopted** | Adopted verifier stdlib row on `main`. |
| `hLamportsCarried : PoolLamportsCarried cellLamports` + per-tx `EntryLamportsBefore cellLamports accounts t.1.before` | **Open named (carried-cell SDK/runtime row)** | Parallel to adopted `PoolBorrowCarried` + `EntryLamports`; replaces broken single-snapshot `hBeforeSync`. |
| `hRow : AccountWriteBoundary.transferLamportsPoolFnV2 post` (inside `OracleNativeTxClass`) | **Adopted** | Adopted V2 Pool lamport-transfer row (`contracts/NativeSolRuntimeBoundaryV2.lean`); unconditionally inhabited by `concreteTransferLamportsPost`. |
| `hRule : SolanaRuntime.nativeVaultOutsideRuleV2` (inside `OracleNativeTxClass`) | **Adopted** | Adopted V2 Solana runtime ownership row (`contracts/NativeSolRuntimeBoundaryV2.lean`). |
| `pkNe : PubkeyNeContract`, `pkEq : PubkeyEqContract`, `vecEmpty : VecIsEmptyContract` (inside `OracleNativeTxClass`) | **Adopted** | Adopted SDK contracts from `AspisNativePhysicalSeq`. |
| `oracleTerminalHost dc lc H` in `hEntry` & `hCall` (CPI boundary `M-F1-1`) | **Open named** | Runtime CPI boundary assumption that Pool's `invoke` runs `AspisX1` on the Pool's encoded bytes and 7 snapshotted accounts; equality with `stage2_owned` at `H_real` under `RuntimeSha256Value.digest H_real` is proved (`oracleVerifier_eq_stage2_owned_at_Hreal`). |
| `hAligned : ∀ H, NativeCampaignAligned ...` (class membership `OracleNativeTxClass` + single-oracle `H` alignment) | **Open named** | Class hypothesis (`M-F1-9` exhaustiveness is separate work) + experiment modelling choice that the `i`-th vault-touching tx's verifier call is the `i`-th campaign submission under one `H`. |
| `hThread : ∀ H, Transactions13 ...`, `hInitShape`, `hInitRent`, `hRentPos`, `hk : 1 ≤ k`, `budget : ownReads ≤ Q`, uniform ROM `H`, `D`, `d`, `g`, `dc`, `lc` | **Scope / Model** | Sequential execution, initialized vault, unaided adversary budget, SHA-256 ROM, free parameters. |

### 4.2 SPL Single-World Sequence Bridge (`spl_sequence_debits_backed_single_world`)

| Hypothesis | Status | Notes |
|---|---|---|
| `rowE : poolThenSomeUsize24`, `ContractNe`, `ContractMap`, `ContractUnwrap`, `ContractClone`, `RequestCodecAgreement` (encoder image) | **Discharged** | Removed on `main` `f8885630f3c` or proved in `E2ERequestCodecBridge.lean`. |
| `ContractAny`, `ContractReserve`, `eqContract : SdkTypeModels.poolPubkeyEq`, `runtime : RuntimeSha256Value.digest H` | **Adopted** | Adopted verifier/SDK/runtime rows on `main` (single fixed world `H`). |
| `boundary : RuntimeCpi_RuntimeReturnData.invokeForReturnData (verifierInvocation (ConcreteVerifierAccepts dc lc) response)` | **Adopted / Open named CPI boundary** | Adopted `invokeForReturnData` shape instantiated at `ConcreteVerifierAccepts dc lc` (`M-F1-1` for SPL). |
| `classes : List.Forall₂ (TxClassFee58 pool token key initial) ts observations` | **Open named** | Class hypothesis (`M-F1-9` exhaustiveness is open); internally carries adopted `TxClassFee58` rows (`PoolBorrowCarried`, `EntryData`, `EntryLamports`, `frozenRefuses49`, `tag12Packs47`, `PoolRules45`, `ForeignRules44`, `FailedTransactionRow43`, `preprocess13`, `RuntimeStackHeight`, etc.). |
| `init : Initial11`, `start : before key = initial`, `thread : Transactions13` | **Scope / Model** | Initialized SPL vault and sequential Solana transaction threading. |
| Multi-oracle SPL lifting (`SplHostParametricity`) | **Open named gap** | Verifier half proved (`spl_host_parametricity_verifier_half`); SPL antecedent refactoring to `process_pair_forest_terminal_with_host_v1` remains open. |

Note: Unadopted rows (`RuntimeFaithful31`, `FaithfulLogs6`, `PoolRootSource4`, `CheckpointPoolSource58`) are **NOT** used anywhere in M-F1-3.

---

## 5. Compile Receipts & Environment Verification

- **Build host**: `BUILD_USER@BUILD_HOST`, capped scopes (`systemd-run --user --scope --expand-environment=no -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `lean -j1 -M7000 -DElab.async=false`, admitted via `streamb-slots/turn.sh`).
- **Lean toolchain**: `Lean (version 4.36.0-rc2, x86_64-unknown-linux-gnu, commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a, Release)`.
- **Base revision**: `f8885630f3c` (pin of 9 December 2026).
- **LEAN_PATH**: `OFFLOADS/codex-e2e-f13-20261209/final_objects` (fresh empty directory, 5 `.olean`s, zero filename collisions) prepended to the exact 10 read-only roots from `OFFLOADS/pnland-ed79a5b0bb9/stage/ENVIRONMENT.txt` (`OFFLOADS/pnland-ed79a5b0bb9/stage/objects` + 9 Aeneas/Mathlib/toolchain library roots; zero mixed pins).

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swap | Source SHA-256 (prefix) | `.olean` SHA-256 (prefix) |
|---|---:|---:|---:|---:|---|---|
| `proofs/end-to-end/E2EVerifierSoundness.lean` | 0 | 6.19 | 4,750,944 | 0 | `af91a902f274` | `265535b85fb4` |
| `proofs/end-to-end/E2ERequestCodecBridge.lean` | 0 | 8.56 | 4,396,136 | 0 | `860c6775bf36` | `ab4a73899000` |
| `proofs/end-to-end/E2ESplCustodyBridge.lean` | 0 | 5.60 | 5,045,600 | 0 | `511ca4ce3c57` | `8812ffa645a9` |
| `proofs/end-to-end/E2ENativeDebitsJoin.lean` | 0 | 5.00 | 5,093,468 | 0 | `8e88ddf037ba` | `d728e7ae1db5` |
| `proofs/end-to-end/E2EAudit.lean` | 0 | 4.27 | 5,038,644 | 0 | `06f3eccef34c` | `3ebad7b9365d` |

---

## 6. Axiom Audit (`#print axioms`)

Audited in `proofs/end-to-end/E2EAudit.lean` (`OFFLOADS/codex-e2e-f13-20261209/final_logs/E2EAudit.out`). **Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero new axioms across all 32 audited theorems.**

| Theorem | Total | Standard | Non-Standard (All Existing Translated-Library Opaque Constants) |
|---|---:|---:|---|
| `AspisE2E.CodecBridge.request_pool_encode_verifier_decode`, `pool_encode_verifier_decode_eq` | 3 | 3 | **0** |
| `AspisE2E.Verifier.emitted_withdrawal_decoded_eq`, `emitted_transfer_decoded_eq`, `withdrawal_witness_matches_emitted`, `NativeJoin.transfer_witness_matches_emitted` | 3 | 3 | **0** |
| `AspisE2E.NativeJoin.oracle_call_request_matches_pool` | 4 | 3 | 1 (existing `AspisX2` constant) |
| `AspisE2E.NativeJoin.old_hBeforeSync_inconsistent_two_balances` | 6 | 2 | 4 (existing `AspisX2` `AccountInfo.impl.lamports`/types) |
| `AspisE2E.NativeJoin.carried_lamports_changing_balance_consistent` | 6 | 3 | 3 (existing `AspisX2` `Rc`/`RefCell`/`Pubkey`) |
| `AspisE2E.Verifier.not_rustFails_extracts_valid`, `Custody.callerInputs_validate_eq` | 13 | 3 | 10 (existing `AspisX1`/`solana_*`) |
| `AspisE2E.Verifier.rust_campaign_soundness_strict_d4` | 19 | 3 | 16 (existing `AspisX1`/`solana_*`; down from 24 on 8 Dec) |
| `AspisE2E.NativeJoin.stage2_entry_ok_rustVerdict_true`, `stage2_entry_verifier_witness` | 19 | 3 | 16 (existing `AspisX1`/`solana_*`) |
| `AspisE2E.NativeJoin.oracleVerifier_eq_stage2_owned_at_Hreal` | 22 | 3 | 19 (existing `AspisX1`/`solana_*`) |
| `AspisE2E.NativeJoin.terminal_entrypoint_verify_call` | 43 | 3 | 40 (existing `AspisX2`/`solana_*`) |
| `AspisE2E.Custody.runContext19_{rustVerdict_true,callerImage,verifier_withdrawal_witness,pool_withdrawal_witness}` | 53 | 3 | 50 (existing `AspisX1`/`AspisX2`/`solana_*`; down from 67 on 8 Dec) |
| `AspisE2E.Custody.spl_{withdrawal,fee_withdrawal}_handler_and_layer1` | 59 | 3 | 56 (existing `AspisX2`/`solana_*`) |
| `AspisE2E.NativeJoin.oracleTerminalHost_extracts_entry` | 62 | 3 | 59 (existing `AspisX1`/`AspisX2`/`solana_*`) |
| `AspisE2E.NativeJoin.oracle_native_sequence_solvency_additive`, `oracle_step_backed_of_not_rustFails`, `native_debits_backed_unaided`, `native_debits_backed_unaided_with_kappa`, `spl_host_parametricity_verifier_half` | 69 | 3 | 66 (existing `AspisX1`/`AspisX2`/`solana_*`; down from 85 on 8 Dec) |
| `AspisE2E.Audit.native_debits_campaign_nonvacuous_k2`, `native_debits_backed_unaided_active_nonvacuous` | 69 | 3 | 66 (identical set) |
| `AspisE2E.Custody.spl_sequence_debits_backed_single_world`, `Audit.spl_sequence_debits_backed_single_world_nonvacuous` | 92 | 3 | 89 (existing `AspisX1`/`AspisX2`/`solana_*`) |

---

## 7. Second Pass (`gm-e2ef13b`): Multi-Oracle SPL Lifting, Host-Parametricity Closure, Quantifier Audit & Active-Debit Two-Balance Non-Vacuity

TARGET: Pool-side SPL multi-oracle lifting compatible with the HVZK pin (`codex/hvzk-pin-20261209`, where `AspisX2` is byte-identical and `AspisX1` changed via muted `copy_residual`), compiled on top of the read-only pin3 objects (`OFFLOADS/pnland-ed79a5b0bb9/stage/objects`) in a quiet single-job root (`OFFLOADS/codex-e2e-f13b-20261209`, `CPUQuota=150%`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `nice -n 19`, `-j1`, zero cone/manifest replay).

### 7.1 Before / After Summary

| Dimension | Before (First pass `7f8864b4bc1`) | After (Second pass `gm-e2ef13b`) |
|---|---|---|
| SPL terminal host chain | Hardcoded `SolanaPairForestTerminalHostV1` (`process_pair_forest_terminal_v1`) in `WithdrawAntecedent18`, `FeeAntecedent19`, `TxClassFee58`. | Refactored to arbitrary `vRt : PairForestVerifierRuntimeV1 Unit` via `hostOfVerifierRuntime vRt` and `process_pair_forest_terminal_with_host_v1` in `proofs/end-to-end/E2ESplHostParametric.lean` (**pure `AspisX2`, ZERO `AspisX1` imports**). `oracleTerminalHost dc lc H = hostOfVerifierRuntime (oracleVerifierRuntime dc lc H)` by `rfl`. |
| Named gap `SplHostParametricity` | Only verifier half proved (`spl_host_parametricity_verifier_half`); Pool-side SPL half OPEN. | **CLOSED**: Pool half proved (`AspisE2E.SplHost.spl_host_parametricity_pool_half`), combined with verifier half in `AspisE2E.SplJoin.spl_host_parametricity_closed`. |
| SPL headline theorem | Single-world only (`spl_sequence_debits_backed_single_world`, fixed `H` under `RuntimeSha256Value.digest H`). | **Multi-oracle unaided campaign** matching `native_debits_backed_unaided` / `native_debits_backed_unaided_with_kappa` with identical `(Q + k) / 2^100` (absorbed) and `(Q + k) / 2^100 + kappa (Q + k * 1111)` (unabsorbed) accounting: `spl_debits_backed_unaided_relative` / `spl_debits_backed_unaided_with_kappa_relative` (HVZK-ready with named verifier campaign soundness hypotheses) and `spl_debits_backed_unaided` / `spl_debits_backed_unaided_with_kappa` (pin3-closed). |
| SPL non-vacuity | Single-world 1-tx witness (`spl_sequence_debits_backed_single_world_nonvacuous`). | Structural `k = 2, Q = 0` multi-oracle witness (`spl_debits_campaign_nonvacuous_k2`), carried-cell changing-balance consistency (`spl_carried_data_changing_balance_consistent`), and **active-debit two-balance `k = 2, Q = 0` multi-oracle SPL campaign witness** (`spl_debits_backed_unaided_active_nonvacuous`, proving `b2 < b1 < b0`, `b0 ≠ b1`, `0 < debit1`, `0 < debit2`, `rustVerdict H_0 c1 = true ∧ rustVerdict H_0 c2 = true`, whole premise set). |
| SPL axiom footprint | 92 total (3 standard + 89 existing `AspisX1`/`AspisX2`/`solana_*`). | **65 total (`AspisX1 = 0`)** for Pool-side `spl_host_parametricity_pool_half`; **83 total** (3 standard + 18 `AspisX1` + 56 `AspisX2` + 6 `solana_*`) for multi-oracle `spl_debits_backed_unaided` and `spl_debits_backed_unaided_active_nonvacuous` (down 9 from single-world). |

### 7.2 Before / After Verbatim Statements

#### Before: Single-World SPL Headline (`E2ESplCustodyBridge.lean:791-813`) & Open Gap (`E2ENativeDebitsJoin.lean:1834-1851`)

- `spl_sequence_debits_backed_single_world`: fixed world `H` with `RuntimeSha256Value.digest H`, `boundary : invokeForReturnData ...`, and `List.Forall₂ (TxClassFee58 pool token key initial) ts observations` (see Section 3.6 above).
- Open gap: `SplHostParametricity` (`E2ENativeDebitsJoin.lean:1834-1845`) had only `spl_host_parametricity_verifier_half` proved; SPL custody antecedents hardcoded `process_pair_forest_terminal_v1`.

#### After (Pool-Side Pure `AspisX2` — HVZK-Pin Invariant): `E2ESplHostParametric.lean:2074-2089`

```lean
theorem spl_host_parametricity_pool_half
    (vRt : pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1)
    (ts : List ObservedTransaction13)
    (observations : Observations1)
    (before after : PhysicalAccountState)
    (init : Initial11 token mint pda initial)
    (start : before key = initial)
    (thread : Transactions13 ts before after)
    (classes : List.Forall₂ (TxClassFeeWithHost58 vRt pool token key initial) ts observations) :
    SolvencyConclusion4 pool token key observations before after ∧
    List.Forall₂ (fun _ rss => SplTxDebitOrHostTerminal vRt pool token key rss) ts observations
```

#### After (Closed `SplHostParametricity` & Named HVZK Verifier Soundness Hypotheses): `E2ESplDebitsJoin.lean:72-117,644-658`

```lean
theorem oracleTerminalHost_eq_hostOfVerifierRuntime
    (dc : DataCells) (lc : LamportCells) (H : Bytes → State) :
    oracleTerminalHost dc lc H = hostOfVerifierRuntime (oracleVerifierRuntime dc lc H) :=
  rfl

def VerifierCampaignSoundnessStrictD4
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (g : Bytes → State) : Prop :=
  AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100

def VerifierCampaignSoundnessWithKappa
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (g : Bytes → State) : Prop :=
  AspisBlitzRustFinal.rustCampaignMass D d adv k g ≤
    ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111)
```

#### After (HVZK-Ready Relative Multi-Oracle SPL Headlines): `E2ESplDebitsJoin.lean:784-833`

```lean
theorem spl_debits_backed_unaided_relative
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : (Bytes → State) → AspisX2.account_write.AccountCopyV1)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (observations : (Bytes → State) → Observations1)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInit : ∀ H, Initial11 token mint pda (initial H))
    (hStart : ∀ H, before H key = initial H)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, SplCampaignAligned dc lc cells lamports H pool token key (initial H)
      (ts H) (observations H) (campaignRuns D d adv k H))
    (g : Bytes → State)
    (hVerSound : VerifierCampaignSoundnessStrictD4 D d adv k Q g) :
    (∀ H, SolvencyConclusion4 pool token key (observations H) (before H) (after H)) ∧
    e2eSplDebitsFailureMass D d pool token key adv k observations before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100

theorem spl_debits_backed_unaided_with_kappa_relative
    ... (hVerSound : VerifierCampaignSoundnessWithKappa D d adv k Q g) :
    (∀ H, SolvencyConclusion4 pool token key (observations H) (before H) (after H)) ∧
    e2eSplDebitsFailureMass D d pool token key adv k observations before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111)
```

#### After (Pin3-Closed Multi-Oracle SPL Headlines Matching `native_debits_backed_unaided`): `E2ESplDebitsJoin.lean:846-905`

```lean
theorem spl_debits_backed_unaided
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (pool token key mint pda : solana_pubkey.Pubkey)
    (initial : (Bytes → State) → AspisX2.account_write.AccountCopyV1)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (observations : (Bytes → State) → Observations1)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInit : ∀ H, Initial11 token mint pda (initial H))
    (hStart : ∀ H, before H key = initial H)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, SplCampaignAligned dc lc cells lamports H pool token key (initial H)
      (ts H) (observations H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    (∀ H, SolvencyConclusion4 pool token key (observations H) (before H) (after H)) ∧
    e2eSplDebitsFailureMass D d pool token key adv k observations before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100

theorem spl_debits_backed_unaided_with_kappa
    ... :
    (∀ H, SolvencyConclusion4 pool token key (observations H) (before H) (after H)) ∧
    e2eSplDebitsFailureMass D d pool token key adv k observations before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111)
```

### 7.3 Exact Bound Accounting (All Terms Shown)

The SPL multi-oracle failure mass `e2eSplDebitsFailureMass` satisfies the exact same Pool-to-Verifier reduction and term-by-term accounting as Section 2:

1. **Pool-side deterministic conservation + failure-event reduction (`spl_debits_failure_le_rustCampaignMass`)**:
   - On every oracle `H : Bytes → State`, `SolvencyConclusion4 pool token key (observations H) (before H) (after H)` holds deterministically (`oracle_spl_sequence_solvency`).
   - On every `(H, coins)` avoiding `AspisBlitzRustEmb.rustFails D d (campaignRuns D d adv k H) coins`, every transaction in `(ts H, observations H)` satisfies `SplDebitBackedByWitness` (`oracle_spl_step_backed_of_not_rustFails`, discharging Pool-to-Verifier request agreement via `E2ERequestCodecBridge.pool_encode_verifier_decode_eq` with 3 standard axioms and zero codec contracts).
   - Hence pointwise `indicator (e2eSplDebitsBad ... H coins) ≤ indicator (rustFails ... H coins)`, so taking expectations over uniform `H` on `embDomainF` and `coins : RawCoins`:
     $$\text{e2eSplDebitsFailureMass} \le \text{rustCampaignMass}(D, d, \text{adv}, k, g).$$
2. **Verifier campaign soundness (HVZK-pin named hypotheses vs. pin3 closure)**:
   - On the HVZK pin (`codex/hvzk-pin-20261209`), the verifier bound remains the named hypothesis `VerifierCampaignSoundnessStrictD4` (reference: `AspisE2E.Verifier.rust_campaign_soundness_strict_d4`) or `VerifierCampaignSoundnessWithKappa` (reference: `AspisBlitzRustClean.rust_campaign_soundness_final`).
   - On pin3 (`f8885630f3c`), combining `AspisRR.RoundKSC5.campaign_bound_final` ($\frac{0.03 Q + 0.152 k + 0.1}{2^{100}}$), per-query coupling ($Q \cdot \text{capMax} \le \frac{0.03 Q}{2^{100}}$), verifier-start coupling ($k \cdot \text{verifierCharge40} \le \frac{0.151 k}{2^{100}}$), and Merkle collision $\kappa(Q + 1111 k) = \frac{6 (Q + 1111 k)^2}{2^{256}}$ yields:
     - **Unabsorbed (`spl_debits_backed_unaided_with_kappa`)**: $\frac{Q + k}{2^{100}} + \frac{6 (Q + 1111 k)^2}{2^{256}}$ for all $Q \in \mathbb{N}, 1 \le k$.
     - **Absorbed (`spl_debits_backed_unaided`)**: $\frac{Q + k}{2^{100}}$ for all $Q \in \mathbb{N}, 1 \le k$ (for $Q + k < 2^{100}$, $\kappa(Q + 1111 k) \le \frac{0.001 Q + 0.001 k}{2^{100}}$ gives $\frac{0.061 Q + 0.304 k + 0.1}{2^{100}} \le \frac{Q + k}{2^{100}}$ using $1 \le k$; for $Q + k \ge 2^{100}$, mass $\le 1 \le \frac{Q + k}{2^{100}}$).

### 7.4 Quantifier Audit (Zero Unconstrained `∀` Over Records)

| Predicate / Parameter | Quantifier Shape | Tied to Forward Run / Carried-Cell Check |
|---|---|---|
| `SourceSites18H` / `AtSuccessfulSites18H` | `∀ inputs header marker plan verified dispatch append, SourceSites18H ... → ∃ ...` | **PASS**: all 7 records are uniquely pinned by deterministic forward-run function equalities; machine-checked in `source_sites_unique_with_host18` (`E2ESplHostParametric.lean:221`). |
| `SourceSites19H` / `AtSuccessfulSites19H` | `∀ inputs header marker plan fplan verified dispatch append, SourceSites19H ... → ∃ ...` | **PASS**: all 8 records are uniquely pinned by deterministic forward-run function equalities; machine-checked in `source_sites_unique_with_host19` (`E2ESplHostParametric.lean:834`). |
| `cells : PoolCellBytes`, `lamports : PoolCellLamports` | ONE global `(cells, lamports)` across the campaign (`PoolBorrowCarried cells`, per-tx `EntryData cells`, `EntryLamports lamports`, `ReadMetadata10 cells lamports`). | **PASS**: carried-cell model (no physical-state snapshot in `PoolBorrowCarried`); changing-balance joint consistency proved in `spl_carried_data_changing_balance_consistent` (`E2EAudit.lean:565`) and exercised across `b0 ≠ b1` in `spl_debits_backed_unaided_active_nonvacuous`. |
| `WriteAt10`, `readonlyAccountsAt18`, `unpassedAccountsAt18`, `copyTwoDataAt`, `amountEffectAt`, `domainKeptAt30`, `stackHeightAt` | Occurrence-indexed to the single reached execution node `[verifier]` / `[child]` / `[root]` at index `0`. | **PASS**: no universal alternate-before state or unguarded all-account quantifier. |
| `OracleSplTxClass` / `SplCampaignAligned` | Per-step alignment `(ts.zip observations)` with `campaignRuns D d adv k H`; `hCall : OracleTerminalVerifierCall H pool (Entry18/19 a) data c` pins `inputs`, `requestBytes`, `c.data`, and `Stage2.entry` to the exact transaction's `(pool, a, data)`. | **PASS**: zero unconstrained `∀` over layouts, accounts, amounts, or snapshots. |

### 7.5 Active-Debit Two-Balance SPL Non-Vacuity (`E2EAudit.lean:565-1002`)

1. `spl_carried_data_changing_balance_consistent` (`E2EAudit.lean:565`): proves that ONE global `cells : PoolCellBytes` is jointly consistent with `EntryData cells` across two distinct SPL vault data states (`d1.deref ≠ d2.deref`) on the same vault pubkey.
2. `spl_debits_campaign_nonvacuous_k2` (`E2EAudit.lean:614`): unconditional structural `k = 2, Q = 0` multi-oracle SPL campaign witness (zero terminal SDK equations) directly instantiating `spl_debits_backed_unaided` and `spl_debits_backed_unaided_with_kappa`.
3. `withdraw_with_host_exact_balance_drop` (`E2EAudit.lean:684`): proves directly from `WithdrawAntecedent18H` that every host-parametric SPL withdrawal strictly decreases `vaultAmount1` by `debit = debits16 ... > 0` (`aEnd + debit = aBase`, `aEnd < aBase`).
4. `spl_debits_backed_unaided_active_nonvacuous` (`E2EAudit.lean:770`): **active-debit two-balance `k = 2, Q = 0` multi-oracle SPL campaign witness** instantiating the **whole premise set** of `spl_debits_backed_unaided` and `spl_debits_backed_unaided_with_kappa`:
   - Shares ONE global `(cells, lamports)` across two consecutive committed SPL withdrawals `tx1`, `tx2` at `H_0` with exact sequential state link `root2.pre = root1.post` (and clean `foreign` empty transactions at `H ≠ H_0`);
   - Proves (without assuming distinctness separately) strictly positive debits `0 < debit1`, `0 < debit2`, exact balance equations `b1 + debit1 = b0`, `b2 + debit2 = b1`, and **two distinct SPL vault entry balances** `b2 < b1 < b0` (`b0 ≠ b1`);
   - Proves both verifier calls accept at `H_0` (`rustVerdict H_0 c1 = true ∧ rustVerdict H_0 c2 = true`), deterministic `∀ H, SolvencyConclusion4 ...`, and both probabilistic bounds `≤ (0 + 2) / 2^100` and `≤ (0 + 2) / 2^100 + kappa (0 + 2 * 1111)`.

### 7.6 Second-Pass Compile Receipts (Quiet Build Host)

- **Build host**: `BUILD_USER@BUILD_HOST`, free disk verified `72 GiB` (`≥ 60 GiB` floor).
- **Quiet scope**: ONE Lean compile at a time (`-j1`), `systemd-run --user --scope --expand-environment=no -p CPUQuota=150% -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`, `nice -n 19`, `lean -j1 -M7000 -DElab.async=false`.
- **Object root**: `OFFLOADS/codex-e2e-f13b-20261209/objects` (4 unchanged first-pass `.olean`s verified by SHA-256 and hard-linked + 3 newly compiled `.olean`s) prepended to the read-only pin3 root `OFFLOADS/pnland-ed79a5b0bb9/stage/objects` and the 9 library roots from `ENVIRONMENT.txt`. Zero cone/manifest replay.

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swap | Source SHA-256 (prefix) | `.olean` SHA-256 (prefix) |
|---|---:|---:|---:|---:|---|---|
| `proofs/end-to-end/E2ESplHostParametric.lean` | 0 | 12.32 | 5,108,404 | 0 | `965f0d05ef41` | `db94d58736a5` |
| `proofs/end-to-end/E2ESplDebitsJoin.lean` | 0 | 4.15 | 5,178,640 | 0 | `3e6f2a392e20` | `f3ed60737853` |
| `proofs/end-to-end/E2EAudit.lean` | 0 | 5.66 | 5,187,900 | 0 | `275ede17ea63` | `81b7116b8dd0` |

### 7.7 Second-Pass Axiom Audit (`#print axioms`)

Audited in `proofs/end-to-end/E2EAudit.lean` (`OFFLOADS/codex-e2e-f13b-20261209/logs/E2EAudit.out`). **58 total audited theorems across `proofs/end-to-end/`; ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO new axioms.**

| Theorem (Second Pass) | Total | Standard | Non-Standard (All Existing Translated-Library Opaque Constants) |
|---|---:|---:|---|
| `AspisE2E.Audit.spl_carried_data_changing_balance_consistent` | 6 | 3 | 3 (`AspisX1=0`, `AspisX2=2`, `solana_*=1`) |
| `AspisE2E.SplHost.host_dispatch_with_runtime` | 21 | 3 | 18 (`AspisX1=0`, `AspisX2=14`, `solana_*=4`) |
| `AspisE2E.SplHost.verifier_return_with_runtime` | 23 | 3 | 20 (`AspisX1=0`, `AspisX2=16`, `solana_*=4`) |
| `AspisE2E.SplJoin.oracleTerminalHost_eq_hostOfVerifierRuntime` | 39 | 3 | 36 (`AspisX1=18`, `AspisX2=14`, `solana_*=4`) |
| `AspisE2E.SplHost.source_sites_unique_with_host18`, `source_sites_unique_with_host19` | 50 | 3 | 47 (`AspisX1=0`, `AspisX2=41`, `solana_*=6`) |
| `AspisE2E.SplHost.{full_of_weak_with_host18, withdraw_layer1_with_host25, withdraw_step_with_host58, full_of_weak_with_host19, withdraw_fee_layer1_with_host30, fee_step_with_host58}`, `Audit.withdraw_with_host_exact_balance_drop` | 57 | 3 | 54 (`AspisX1=0`, `AspisX2=48`, `solana_*=6`) |
| `AspisE2E.SplHost.{sequence_solvency_with_host58, txClass_with_host_debit_or_terminal, spl_host_parametricity_pool_half}` | 65 | 3 | 62 (`AspisX1=0`, `AspisX2=56`, `solana_*=6`) |
| `AspisE2E.SplJoin.{spl_host_parametricity_closed, oracle_spl_sequence_solvency, oracle_spl_step_backed_of_not_rustFails, spl_debits_failure_le_rustCampaignMass, spl_debits_backed_unaided_relative, spl_debits_backed_unaided_with_kappa_relative, spl_debits_backed_unaided, spl_debits_backed_unaided_with_kappa}`, `Audit.{spl_debits_campaign_nonvacuous_k2, spl_debits_backed_unaided_active_nonvacuous}` | 83 | 3 | 80 (`AspisX1=18`, `AspisX2=56`, `solana_*=6`) |

## HVZK re-check (10 December 2026)

TARGET: HVZK pin `codex/hvzk-pin-20261209` (`e8b9f0a16db`), merged into `M-F1-3`'s base (clean merge, no conflicts, no edits to any merged file). Branch: `codex/e2e-f13-hvzk-20261210`.
Build host: BUILD_USER@BUILD_HOST. Object root: OFFLOADS/e2e-hvzk-recheck-20261210/objects-f13 placed first, then the complete HVZK cone root (OFFLOADS/hvzk2-20261209/cone-root/objects and the library roots of its `paths.txt`); no pnland root in the path. The E2E modules are flat top-level modules absent from the cone root, so no top-level-directory shadowing arose and no cone object was rebuilt or linked. One Lean compile at a time, each in its own `systemd-run --user --scope` (MemoryHigh=6G, MemoryMax=8G, MemorySwapMax=0, TasksMax=256), `lean -j 1 -M 7000 -DElab.async=false`, Lean 4.36.0-rc2. No cone, full or manifest replay; no module was compiled twice. Host free disk stayed above the 60 GiB floor.

RESULT: every module compiled on the first attempt, exit 0, swap 0, peak RSS below 6.6 GB. **Zero repairs: no source file of this branch changed.** The source SHA-256 prefixes below equal those of the pre-HVZK receipts. No imported verifier theorem used by these modules was renamed or retired (the 42 removed declarations of HVZK-PIN-STEP2.md section 3 are prover and completeness declarations that no module of this branch imports). The headline statements are unchanged.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swap | Source SHA-256 (prefix) |
|---|---:|---:|---:|---:|---|
| `E2ERequestCodecBridge` | 0 | 7.62 | 4,554,652 | 0 | `860c6775bf36` |
| `E2EVerifierSoundness` | 0 | 4.23 | 4,940,392 | 0 | `af91a902f274` |
| `E2ESplCustodyBridge` | 0 | 4.61 | 5,236,684 | 0 | `511ca4ce3c57` |
| `E2ENativeDebitsJoin` | 0 | 4.21 | 5,276,428 | 0 | `8e88ddf037ba` |
| `E2ESplHostParametric` | 0 | 12.17 | 5,158,548 | 0 | `965f0d05ef41` |
| `E2ESplDebitsJoin` | 0 | 4.16 | 5,242,696 | 0 | `3e6f2a392e20` |
| `E2EAudit` | 0 | 5.40 | 5,250,536 | 0 | `275ede17ea63` |

Compile order: dependency order of the seven modules (E2ERequestCodecBridge, E2EVerifierSoundness, E2ESplCustodyBridge, E2ENativeDebitsJoin, E2ESplHostParametric, E2ESplDebitsJoin, E2EAudit). The two Pool-only SPL modules (`E2ESplHostParametric` and its dependents) were also compiled; the whole `proofs/end-to-end` directory of the branch is covered.

`#print axioms` (from `E2EAudit`, 58 theorems): no `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`, no new axiom. The per-theorem axiom counts are identical to sections 6 and 7.7 (pre-HVZK): 3 for the codec and emitted-decoding theorems; 4, 6, 6 for `oracle_call_request_matches_pool`, `old_hBeforeSync_inconsistent_two_balances`, `carried_lamports_changing_balance_consistent`; 13 for `not_rustFails_extracts_valid` and `callerInputs_validate_eq`; 19 for `rust_campaign_soundness_strict_d4`, `stage2_entry_ok_rustVerdict_true`, `stage2_entry_verifier_witness`; 22, 43, 53, 59, 62 as listed; 69 for `native_debits_backed_unaided`, `native_debits_backed_unaided_with_kappa`, `oracle_step_backed_of_not_rustFails`, `oracle_native_sequence_solvency_additive`, `spl_host_parametricity_verifier_half`, and the two native non-vacuity theorems; 92 for `spl_sequence_debits_backed_single_world` and its non-vacuity theorem; 83 for every `SplJoin` headline including `spl_debits_backed_unaided(_with_kappa)(_relative)`; 21, 23, 39, 50, 57, 65 for the `SplHost`/`SplJoin` rows of 7.7. Only the counts were compared (the old `.out` files are no longer on the host); the standard/non-standard split matches the tables of sections 6 and 7.7 in every row. The retained named verifier-campaign hypotheses (`VerifierCampaignSoundnessStrictD4`, `VerifierCampaignSoundnessWithKappa`) are unchanged. The pin3-closed SPL headlines `spl_debits_backed_unaided` and `spl_debits_backed_unaided_with_kappa` still elaborate against the HVZK `rust_campaign_soundness_*` theorems.

Logs: OFFLOADS/e2e-hvzk-recheck-20261210/logs/f13-*.log; receipts receipts-f13.tsv in the same directory.
