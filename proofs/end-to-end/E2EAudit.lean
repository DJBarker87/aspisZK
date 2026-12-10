import E2ESplDebitsJoin
import AspisTxWithdraw42

/-!
# E2EAudit — Non-Vacuity Exhibits (Structural + Active-Debit Native SOL + Active-Debit SPL) and Axiom Audit

1. `native_debits_campaign_nonvacuous_k2` (unconditional structural non-vacuity, ZERO SDK equations):
   constructs a concrete `k = 2, Q = 0` Native SOL campaign (`rentMin = 890880`, initialized
   Pool-owned 0-byte vault PDA) with `outsideDonation` (+5,000,000 lamports) followed by `failedTx`
   (rolled back), instantiating BOTH `native_debits_backed_unaided` and
   `native_debits_backed_unaided_with_kappa`.
2. `native_debits_backed_unaided_active_nonvacuous` (ACTIVE-DEBIT TWO-BALANCE non-vacuity for Native SOL):
   relative to explicit SDK/entrypoint return equations for two concrete Native SOL withdrawals at
   one oracle `H_0`, constructs a concrete `k = 2, Q = 0` campaign executing TWO consecutive
   committed `nativeWithdraw` transactions at TWO DISTINCT vault balances
   (`5,890,880 → 3,890,880` with `wit = 2`, then `3,890,880 → 2,890,880` with `wit = 1`, total
   `sumWithdrawn (deltas H_0) = 3 > 0`), satisfying ONE global `PoolLamportsCarried cellLamports`,
   per-tx `EntryLamportsBefore`, `Transactions13`, and `∀ H, NativeCampaignAligned ...`
   simultaneously (gracefully aborting as `failedTx` on `H ≠ H_0`), and directly instantiating BOTH
   `native_debits_backed_unaided` and `native_debits_backed_unaided_with_kappa` with strictly
   positive debits (`sumWithdrawn (deltas H_0) = 3`) and both verifier calls accepting at `H_0`
   (`rustVerdict H_0 c1 = true ∧ rustVerdict H_0 c2 = true`).
3. `spl_sequence_debits_backed_single_world_nonvacuous` (ACTIVE-DEBIT non-vacuity for SPL):
   relative to a concrete SPL withdrawal `WithdrawAntecedent18w` root (`WitnessRoot22`, `TxOf42`,
   `Rss42`) and the single-world runtime/CPI rows, constructs a concrete 1-transaction SPL sequence
   `ts = [tx]`, `observations = [rss]` satisfying EVERY hypothesis of
   `spl_sequence_debits_backed_single_world` and proving BOTH `SolvencyConclusion4` AND strictly
   positive SPL debits (`0 < debits16 ...`) backed by an accepted `AspisX1` proof (`rustVerdict H c = true`)
   whose witness matches `pub_pool`.
4. Emits `#print axioms` for every proved theorem across `E2ERequestCodecBridge`,
   `E2EVerifierSoundness`, `E2ESplCustodyBridge`, `E2ENativeDebitsJoin`, and `E2EAudit`.

Zero `sorry`, zero `native_decide`, zero new axioms.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.Audit

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix4 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.BorrowFix41
open AspisRefine.BorrowFix42 AspisRefine.BorrowFix45 AspisRefine.BorrowFix49
open AspisRefine.BorrowFix51 AspisRefine.BorrowFix58 AspisRefine.FeeL1
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16 AspisRefine.Pool.VaultConfig.Split11
open AspisR1 OraclePortStoredExperimentC4 SpendRelation
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisBlitzRustCampW2 AspisBlitzRustConv AspisBlitzRustConvW2 AspisBlitzRustConvW5
open AspisE2E.CodecBridge AspisE2E.Verifier AspisE2E.Custody AspisE2E.NativeJoin
open AspisE2E.SplHost AspisE2E.SplJoin

attribute [local instance] Classical.propDecidable

/-! ## 1. Unconditional Native SOL Structural Non-Vacuity (`k = 2, Q = 0`, zero SDK equations) -/

/-- Concrete machine-checked structural non-vacuity check for `native_debits_backed_unaided` and
`native_debits_backed_unaided_with_kappa`: exhibits a concrete `k = 2, Q = 0` Native SOL campaign
over an initialized Pool-owned 0-byte native vault PDA (`rentMin = 890880` lamports) with:
- step 1 (`outsideDonation`): vault lamports increase from `890880` to `5890880`,
- step 2 (`failedTx`): transaction aborts and rolls back to `5890880` lamports,
satisfying ALL structural campaign hypotheses (`hLamportsCarried`, `hRentPos`, `hk`, `budget`,
`hInitShape`, `hInitRent`, `hThread`, `hAligned`) simultaneously and directly instantiating both
the absorbed and unabsorbed join theorems. -/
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
      ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (0 + 2 * 1111) := by
  intro s0 s1 adv
  let tx1 : ObservedTransaction13 :=
    ({ instructions := []
       before := s0
       entry := s0
       tentative := s1
       rolledBack := s0
       committed := true }, [])
  let tx2 : ObservedTransaction13 :=
    ({ instructions := []
       before := s1
       entry := s1
       tentative := s0
       rolledBack := s1
       committed := false }, [])
  have hRentPos : 0 < 890880 := by decide
  have hk : 1 ≤ 2 := by decide
  have hBudget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H 2 [] [] ≤ 0 := by
    intro H V
    simp [ownReads, adv, AspisV8R19.MemoizedProgramLaw.eval]
  have hInitShape : ∀ _ : Bytes → State, NativeVaultShape program_id (s0 vaultKey) := by
    intro _
    exact ⟨rfl, hEmpty⟩
  have hInitRent : ∀ _ : Bytes → State, 890880 ≤ (s0 vaultKey).copied_lamports.val := by
    intro _
    exact le_refl _
  have hThread : ∀ _ : Bytes → State, Transactions13 [tx1, tx2] s0 s1 := by
    intro _
    exact ⟨rfl, ⟨rfl, rfl⟩⟩
  have hOutsideRule :
      AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2
        program_id vaultKey tx1.1.committed (txNoCallTo program_id tx1.1) tx1.1.before tx1.1.after := by
    intro _ _ _ _ _
    refine ⟨rfl, hEmpty, ?_⟩
    show (890880#u64).val ≤ (5890880#u64).val
    decide
  have hNoPool : txNoCallTo program_id tx1.1 := by
    intro e he
    cases he
  have hAligned : ∀ H, NativeCampaignAligned dc lc cellLamports H program_id vaultKey 890880
      [tx1, tx2] [(0, 0), (0, 0)] (campaignRuns D d adv 2 H) := by
    intro H
    refine ⟨rfl, ?_⟩
    unfold campaignRuns shadow
    simp only [List.zip_cons_cons, List.zip_nil_right]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact OracleNativeTxClass.outsideDonation rfl hNoPool hOutsideRule rfl rfl
    · exact OracleNativeTxClass.failedTx rfl rfl rfl rfl
  have hAbs := native_debits_backed_unaided
    D d ContractAny ContractReserve dc lc cellLamports hLamportsCarried
    program_id vaultKey 890880 hRentPos adv 2 0 hk hBudget
    (fun _ => [tx1, tx2]) (fun _ => [(0, 0), (0, 0)]) (fun _ => s0) (fun _ => s1)
    hInitShape hInitRent hThread hAligned g
  have hKap := native_debits_backed_unaided_with_kappa
    D d ContractAny ContractReserve dc lc cellLamports hLamportsCarried
    program_id vaultKey 890880 hRentPos adv 2 0 hk hBudget
    (fun _ => [tx1, tx2]) (fun _ => [(0, 0), (0, 0)]) (fun _ => s0) (fun _ => s1)
    hInitShape hInitRent hThread hAligned g
  exact ⟨hAbs.1, hAbs.2, hKap.2⟩

/-! ## 2. Active-Debit Two-Balance Native SOL Non-Vacuity (`sumWithdrawn = 3 > 0`, two distinct vault balances) -/

/-- **Active-Debit Two-Balance Non-Vacuity Theorem for Native SOL (`native_debits_backed_unaided` and
`native_debits_backed_unaided_with_kappa`)**:
Relative to explicit SDK/entrypoint return equations for two concrete Native SOL terminal withdrawal
calls at one oracle `H_0` (`hEntry1` withdrawing `2` units from vault balance `5,890,880` to `3,890,880`,
and `hEntry2` withdrawing `1` unit from vault balance `3,890,880` to `2,890,880`, under ONE shared
`PoolLamportsCarried cellLamports` — demonstrating multi-balance consistency where the old
`hBeforeSync` was inconsistent!):
exhibits a concrete `k = 2, Q = 0` campaign `(adv, ts, deltas, before, after)` satisfying EVERY
hypothesis of `native_debits_backed_unaided` and `native_debits_backed_unaided_with_kappa`
simultaneously, and proves:
1. At `H_0`, BOTH transactions commit as active `nativeWithdraw` debits (`deltas H_0 = [(0, 2), (0, 1)]`,
   `sumWithdrawn (deltas H_0) = 3 > 0`), decreasing the vault across two distinct balances
   `(before H_0 vaultKey).copied_lamports.val = 5890880` → `(after H_0 vaultKey).copied_lamports.val = 2890880`;
2. At `H_0`, BOTH verifier submissions genuinely accept (`rustVerdict H_0 c1 = true ∧ rustVerdict H_0 c2 = true`);
3. Deterministic Native SOL vault conservation holds for EVERY `H : Bytes → State`;
4. BOTH probabilistic bounds (`≤ (0 + 2) / 2^100` absorbed AND `≤ (0 + 2) / 2^100 + kappa (0 + 2 * 1111)`
   unabsorbed) hold directly by instantiating the two headline theorems. -/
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
    -- Concrete Transaction 1 (vault 5,890,880 -> 3,890,880, wit = 2)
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
    -- Concrete Transaction 2 (vault 3,890,880 -> 2,890,880, wit = 1)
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
    -- Concrete initial state s0 (vault = 5,890,880, dest = 1,000,000) and per-tx EntryLamports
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
      -- Non-trivial active-debit witness at H_0:
      deltas H_0 = [(0, 2), (0, 1)] ∧
      sumWithdrawn (deltas H_0) = 3 ∧
      (before H_0 vaultKey).copied_lamports.val = 5890880 ∧
      (after H_0 vaultKey).copied_lamports.val = 2890880 ∧
      rustVerdict H_0 c1 = true ∧
      rustVerdict H_0 c2 = true ∧
      -- Direct instantiation of BOTH headline theorems:
      (∀ H,
        NativeVaultShape program_id (after H vaultKey) ∧
        890880 ≤ (after H vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
      e2eNativeDebitsFailureMass D d program_id vaultKey 890880 adv 2 deltas before after g ≤
        ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 ∧
      e2eNativeDebitsFailureMass D d program_id vaultKey 890880 adv 2 deltas before after g ≤
        ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (0 + 2 * 1111) := by
  -- Extract the exact verifier EntryContexts c1, c2 from hEntry1, hEntry2
  obtain ⟨c1, hCall1⟩ := oracleTerminalHost_extracts_entry inst dc lc H_0 program_id accounts1
    data1 slot1 rent rt1 rt1Out () () hEntry1
  obtain ⟨c2, hCall2⟩ := oracleTerminalHost_extracts_entry inst dc lc H_0 program_id accounts2
    data2 slot2 rent rt2 rt2Out () () hEntry2
  -- Extract verifier acceptance at H_0 for both c1 and c2
  have hVerd1 : rustVerdict H_0 c1 = true := by
    obtain ⟨_, _, bytes1, _, _, _, hStage1⟩ := hCall1
    exact (stage2_entry_ok_rustVerdict_true D d ContractAny H_0 c1 bytes1 hStage1).1
  have hVerd2 : rustVerdict H_0 c2 = true := by
    obtain ⟨_, _, bytes2, _, _, _, hStage2⟩ := hCall2
    exact (stage2_entry_ok_rustVerdict_true D d ContractAny H_0 c2 bytes2 hStage2).1
  -- Build the concrete states s0 (5,890,880) -> s1 (3,890,880) -> s2 (2,890,880)
  let s0 : AspisX2.PhysicalAccountState := fun k =>
    if k = vaultKey then { copied_owner := program_id, copied_lamports := 5890880#u64, copied_data := emptyVec }
    else { copied_owner := program_id, copied_lamports := 1000000#u64, copied_data := emptyVec }
  let s1 : AspisX2.PhysicalAccountState := fun k =>
    if k = vaultKey then { copied_owner := program_id, copied_lamports := 3890880#u64, copied_data := emptyVec }
    else if k = destKey then { copied_owner := program_id, copied_lamports := 3000000#u64, copied_data := emptyVec }
    else { copied_owner := program_id, copied_lamports := 1000000#u64, copied_data := emptyVec }
  let s2 : AspisX2.PhysicalAccountState := fun k =>
    if k = vaultKey then { copied_owner := program_id, copied_lamports := 2890880#u64, copied_data := emptyVec }
    else if k = destKey then { copied_owner := program_id, copied_lamports := 4000000#u64, copied_data := emptyVec }
    else { copied_owner := program_id, copied_lamports := 1000000#u64, copied_data := emptyVec }
  let tx1Active : ObservedTransaction13 :=
    ({ instructions := [], before := s0, entry := s0, tentative := s1, rolledBack := s0, committed := true }, [])
  let tx2Active : ObservedTransaction13 :=
    ({ instructions := [], before := s1, entry := s1, tentative := s2, rolledBack := s1, committed := true }, [])
  let txFail : ObservedTransaction13 :=
    ({ instructions := [], before := s0, entry := s0, tentative := s0, rolledBack := s0, committed := false }, [])
  -- Concrete 2-round zero-query adversary submitting c1 then c2
  let adv : Adversary Bytes State EntryContext := fun _ hist =>
    match hist with
    | [] => .done c1
    | _ => .done c2
  let ts : (Bytes → State) → List ObservedTransaction13 := fun H =>
    if H = H_0 then [tx1Active, tx2Active] else [txFail, txFail]
  let deltas : (Bytes → State) → List (Nat × Nat) := fun H =>
    if H = H_0 then [(0, 2), (0, 1)] else [(0, 0), (0, 0)]
  let before : (Bytes → State) → AspisX2.PhysicalAccountState := fun _ => s0
  let after : (Bytes → State) → AspisX2.PhysicalAccountState := fun H =>
    if H = H_0 then s2 else s0
  have hRentPos : 0 < 890880 := by decide
  have hk : 1 ≤ 2 := by decide
  have hBudget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H 2 [] [] ≤ 0 := by
    intro H V
    simp [ownReads, adv, AspisV8R19.MemoizedProgramLaw.eval]
  have hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey) := by
    intro _
    simp only [before, s0, if_pos rfl]
    exact ⟨rfl, hEmpty⟩
  have hInitRent : ∀ H, 890880 ≤ (before H vaultKey).copied_lamports.val := by
    intro _
    simp only [before, s0, if_pos rfl]
    decide
  have hThread : ∀ H, Transactions13 (ts H) (before H) (after H) := by
    intro H
    by_cases hH : H = H_0
    · simp only [ts, before, after, if_pos hH]
      exact ⟨rfl, ⟨rfl, rfl⟩⟩
    · simp only [ts, before, after, if_neg hH]
      exact ⟨rfl, ⟨rfl, rfl⟩⟩
  have hSub1 : U64.wrapping_sub 5890880#u64 2000000#u64 = 3890880#u64 := by decide
  have hAdd1 : U64.wrapping_add 1000000#u64 2000000#u64 = 3000000#u64 := by decide
  have hSub2 : U64.wrapping_sub 3890880#u64 1000000#u64 = 2890880#u64 := by decide
  have hAdd2 : U64.wrapping_add 3000000#u64 1000000#u64 = 4000000#u64 := by decide
  have hPost1 : ∀ (va da : AspisX2.solana_account_info.AccountInfo) (amt : U64),
      va.key = vaultKey → da.key = destKey → amt.val = 2 * NATIVE_SOL_UNIT →
      s1 = AspisContracts.concreteTransferLamportsPost va da amt s0 := by
    intro va da amt hvk hdk hamt
    have hamtEq : amt = 2000000#u64 := by
      apply UScalar.val_eq_imp
      simpa [NATIVE_SOL_UNIT] using hamt
    subst hamtEq
    funext k
    dsimp only [AspisContracts.concreteTransferLamportsPost, s1, s0]
    rw [hvk, hdk]
    by_cases hkv : k = vaultKey
    · subst hkv
      simp [hSub1]
    · by_cases hkd : k = destKey
      · subst hkd
        simp [hkv, hAdd1]
      · simp [hkv, hkd]
  have hPost2 : ∀ (va da : AspisX2.solana_account_info.AccountInfo) (amt : U64),
      va.key = vaultKey → da.key = destKey → amt.val = 1 * NATIVE_SOL_UNIT →
      s2 = AspisContracts.concreteTransferLamportsPost va da amt s1 := by
    intro va da amt hvk hdk hamt
    have hamtEq : amt = 1000000#u64 := by
      apply UScalar.val_eq_imp
      simpa [NATIVE_SOL_UNIT] using hamt
    subst hamtEq
    funext k
    dsimp only [AspisContracts.concreteTransferLamportsPost, s2, s1]
    rw [hvk, hdk]
    by_cases hkv : k = vaultKey
    · subst hkv
      simp [hSub2]
    · by_cases hkd : k = destKey
      · subst hkd
        simp [hkv, hAdd2]
      · simp [hkv, hkd]
  have hAligned : ∀ H, NativeCampaignAligned dc lc cellLamports H program_id vaultKey 890880
      (ts H) (deltas H) (campaignRuns D d adv 2 H) := by
    intro H
    by_cases hH : H = H_0
    · subst hH
      refine ⟨by simp [ts, deltas], ?_⟩
      simp only [ts, deltas, if_pos rfl]
      unfold campaignRuns shadow
      simp only [adv, AspisV8R19.MemoizedProgramLaw.eval, List.zip_cons_cons, List.zip_nil_right]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact OracleNativeTxClass.nativeWithdraw inst pkNe pkEq accounts1 data1 slot1 rent
          rt1 rt1Out () () AspisContracts.concreteTransferLamportsPost rfl
          AspisContracts.transferLamportsPoolFnV2_satisfier
          ⟨890880#u64, hRentEq, Nat.le_refl _⟩
          hEntryLam1 hEntry1 hCall1 hNative1
          (fun inputs hL => let ⟨⟨p, hp, _⟩, hf⟩ := hKind1 inputs hL; ⟨⟨p, hp⟩, hf⟩)
          rfl
          (fun inputs pub hL hP => by
            obtain ⟨⟨p, hp, hamt⟩, _⟩ := hKind1 inputs hL
            rw [hP] at hp
            cases hp
            rw [hamt]; rfl)
          (fun inputs va da lay rm cl rt1m wp hL hP hVi hDi hAmt => by
            obtain ⟨hvk, hdk⟩ := hVaultKey1 inputs lay rm wp cl rt1m va da hL hP hVi hDi
            exact ⟨hvk, hPost1 va da wp.amount hvk hdk hAmt⟩)
      · exact OracleNativeTxClass.nativeWithdraw inst pkNe pkEq accounts2 data2 slot2 rent
          rt2 rt2Out () () AspisContracts.concreteTransferLamportsPost rfl
          AspisContracts.transferLamportsPoolFnV2_satisfier
          ⟨890880#u64, hRentEq, Nat.le_refl _⟩
          hEntryLam2 hEntry2 hCall2 hNative2
          (fun inputs hL => let ⟨⟨p, hp, _⟩, hf⟩ := hKind2 inputs hL; ⟨⟨p, hp⟩, hf⟩)
          rfl
          (fun inputs pub hL hP => by
            obtain ⟨⟨p, hp, hamt⟩, _⟩ := hKind2 inputs hL
            rw [hP] at hp
            cases hp
            rw [hamt]; rfl)
          (fun inputs va da lay rm cl rt2m wp hL hP hVi hDi hAmt => by
            obtain ⟨hvk, hdk⟩ := hVaultKey2 inputs lay rm wp cl rt2m va da hL hP hVi hDi
            exact ⟨hvk, hPost2 va da wp.amount hvk hdk hAmt⟩)
    · refine ⟨by simp [ts, deltas, if_neg hH], ?_⟩
      simp only [ts, deltas, if_neg hH]
      unfold campaignRuns shadow
      simp only [adv, AspisV8R19.MemoizedProgramLaw.eval, List.zip_cons_cons, List.zip_nil_right]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact OracleNativeTxClass.failedTx rfl rfl rfl rfl
      · exact OracleNativeTxClass.failedTx rfl rfl rfl rfl
  have hAbs := native_debits_backed_unaided
    D d ContractAny ContractReserve dc lc cellLamports hLamportsCarried
    program_id vaultKey 890880 hRentPos adv 2 0 hk hBudget
    ts deltas before after hInitShape hInitRent hThread hAligned g
  have hKap := native_debits_backed_unaided_with_kappa
    D d ContractAny ContractReserve dc lc cellLamports hLamportsCarried
    program_id vaultKey 890880 hRentPos adv 2 0 hk hBudget
    ts deltas before after hInitShape hInitRent hThread hAligned g
  refine ⟨adv, c1, c2, ts, deltas, before, after,
    by simp [deltas],
    by simp [deltas, sumWithdrawn],
    by simp [before, s0],
    by simp [after, s2],
    hVerd1, hVerd2, hAbs.1, hAbs.2, hKap.2⟩

/-! ## 3. Active-Debit SPL Single-World Sequence Non-Vacuity -/

/-- **Active-Debit Non-Vacuity Theorem for `spl_sequence_debits_backed_single_world`**:
Relative to a concrete SPL withdrawal `WitnessRoot22` satisfying `WithdrawAntecedent18w`,
`Raw6`, `PoolRules45`, `frozenRefuses49`, `tag12Packs47`, and the single-world runtime/CPI rows
(`boundary`, `eqContract`, `RuntimeSha256Value.digest H`, `ContractAny`, `ContractReserve`),
exhibits a concrete 1-transaction SPL sequence `ts = [tx]`, `observations = [rss]` (via `TxOf42`
and `Rss42` from `AspisTxWithdraw42`) satisfying EVERY hypothesis of
`spl_sequence_debits_backed_single_world`, and proves the NON-TRIVIAL active-debit conclusion:
1. `SolvencyConclusion4 pool token (a 12).key [rss] tx.1.before tx.1.after`;
2. Strictly positive SPL vault debits `0 < debits16 pool token (a 12).key rss.flatten`;
3. An accepted `AspisX1` verifier `EntryContext` `c` (`RunContext19`, `rustVerdict H c = true`,
   `EntryImage c (callerImage d c)`) whose statement names `pub_pool` with
   `debits16 pool token (a 12).key rss.flatten = pub_pool.amount.val * unit.val` and every extracted
   valid `Rspend decoded w` witness matching `pub_pool`. -/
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
          w.inputValue.val = w.outputValue.val + w.changeValue.val + pub_pool.fee_amount.val) := by
  intro root tx rss
  have hFull := AspisRefine.BorrowFix24.full_of_weak24 rowF trace ant
  have tokenId : AspisX2.vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token :=
    hFull.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have verifierNotPool : dispatch.selected_verifier ≠ pool := by
    rw [selected]; exact hFull.2.2.2.2.1
  have programsDifferent : pool ≠ token := hFull.2.2.2.1
  have tokenNotPool : plan.instruction.program_id ≠ pool := by
    rw [planProgram]; exact fun h => programsDifferent h.symm
  let f : TxFacts41 pool token system root tx rss :=
    txFacts42 pool token system root (Preimage42 root.pre fp prior nonce)
      (systemTokenRow system token systemId tokenId)
      (preprocess42 system systemId root fp prior nonce nonceSystem)
      (poolCalls_withdrawRoot42 pool a wire cells lamports rest dispatch plan verified marker append v dstCopy
        verifierNotPool tokenNotPool)
  let x49 : Tx49 pool token tx rss :=
    Tx49.withdrawal a wire slot rent rt rt cells lamports root
      (AspisRefine.BorrowFix22.EntryInstruction22 pool a wire) 1#usize 1#usize 1 system ant f
  have hCls : TxClassFee58 pool token (a 12).key (tx.1.before (a 12).key) tx rss :=
    TxClassFee58.old (TxClass58.old (TxClass51.kind x49 rfl writes exec rowF trace rules spl))
  have hThread : Transactions13 [tx] tx.1.before tx.1.after := ⟨rfl, rfl⟩
  have hMain := spl_sequence_debits_backed_single_world D d ContractAny ContractReserve
    dc lc response boundary eqContract H runtime pool token (a 12).key mint pda
    (tx.1.before (a 12).key) [tx] [rss] tx.1.before tx.1.after init rfl hThread
    (List.Forall₂.cons hCls List.Forall₂.nil)
  -- Also prove strictly positive debit (> 0) so the RIGHT disjunct of SplTxDebitsBackedSingleWorld holds!
  obtain ⟨_, _, _, _, _, plan', _, _, _, _, _, _, _, hProg', _, _, _, _,
    _, hPos', _, hOp', hRec', _⟩ :=
    AspisRefine.BorrowFix25.withdraw_layer1_25 pool token a wire slot rent rt rt cells lamports root
      (AspisRefine.BorrowFix22.EntryInstruction22 pool a wire) 1#usize 1#usize 1 hFull
  have hInj : Function.Injective (fun i : Fin 18 => (a i).key) := hFull.2.2.2.2.2.2.1
  have hNe : (a 12).key ≠ (a 13).key := fun heq => absurd (hInj heq) (by decide)
  have hDebPos : 0 < debits16 pool token (a 12).key rss.flatten := by
    have hrss : rss.flatten = scopedReceipts16 token [] root := by
      simp [rss, Rss42]
    rw [hrss, hRec']
    unfold debits16
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    unfold contribution4 decodedFlow4
    rw [hOp']
    have hProg'' : ¬ plan'.instruction.program_id ≠ token := not_not.mpr hProg'
    have hNe' : ¬ (some (a 12).key = some (a 13).key) := fun h => hNe (Option.some.inj h)
    simpa [hProg'', hNe'] using hPos'
  have hBacked : SplTxDebitsBackedSingleWorld d dc lc H pool token (a 12).key rss := by
    cases hMain.2 with
    | cons hHead _ => exact hHead
  rcases hBacked with hZero | ⟨run, c, inputs, pub_pool, unit, hProg, hLoad, hPub, hrc, hVerd, hImg, hAmtOr, hWit⟩
  · omega
  · exact ⟨hMain.1, hDebPos, run, c, inputs, pub_pool, unit, hProg, hLoad, hPub, hrc, hVerd, hImg, hAmtOr, hWit⟩

/-! ## 4. Carried-Cell Changing-Balance Consistency for SPL (`PoolBorrowCarried` + `EntryData`) -/

/-- Under ONE global carried-cell data map `cells : PoolCellBytes`, two SPL vault `AccountInfo`
handles `acc1, acc2` for the SAME vault pubkey (`acc1.key = acc2.key`) carrying distinct data
cells (`cells acc1.data ≠ cells acc2.data`, e.g. two distinct SPL token balances) are jointly
consistent with per-transaction `EntryData cells` across two distinct physical states. -/
theorem spl_carried_data_changing_balance_consistent
    (cells : AspisX2.PoolCellBytes)
    (acc1 acc2 : AspisX2.solana_account_info.AccountInfo)
    (d1 d2 : alloc.vec.Vec U8)
    (hne : d1.deref ≠ d2.deref)
    (_hKey : acc1.key = acc2.key)
    (hC1 : cells acc1.data = d1.deref)
    (hC2 : cells acc2.data = d2.deref)
    (owner : solana_pubkey.Pubkey) (lam : U64)
    (ix1 ix2 : AspisX2.solana_instruction.Instruction) :
    ∃ (before1 before2 : AspisX2.PhysicalAccountState),
      (before1 acc1.key).copied_data.deref ≠ (before2 acc1.key).copied_data.deref ∧
      AspisContracts.EntryData cells (Array.to_slice (Array.make 1#usize [acc1]))
        (.call ix1 (Array.to_slice (Array.make 1#usize [acc1])) [] before1 before1 true (.atom before1 before1)) ∧
      AspisContracts.EntryData cells (Array.to_slice (Array.make 1#usize [acc2]))
        (.call ix2 (Array.to_slice (Array.make 1#usize [acc2])) [] before2 before2 true (.atom before2 before2)) := by
  let s1 : AspisX2.PhysicalAccountState := fun _ =>
    { copied_owner := owner, copied_lamports := lam, copied_data := d1 }
  let s2 : AspisX2.PhysicalAccountState := fun _ =>
    { copied_owner := owner, copied_lamports := lam, copied_data := d2 }
  refine ⟨s1, s2, hne, ?_, ?_⟩
  · intro i acc hi
    unfold Slice.index_usize at hi
    cases hget : (Array.to_slice (Array.make 1#usize [acc1]))[i]? with
    | none => rw [hget] at hi; simp at hi
    | some a =>
      rw [hget] at hi
      have ha : a = acc := Result.ok_injective hi
      subst ha
      have hlist : ([acc1] : List AspisX2.solana_account_info.AccountInfo)[i.val]? = some a := hget
      cases List.mem_singleton.mp (List.mem_of_getElem? hlist)
      exact hC1
  · intro i acc hi
    unfold Slice.index_usize at hi
    cases hget : (Array.to_slice (Array.make 1#usize [acc2]))[i]? with
    | none => rw [hget] at hi; simp at hi
    | some a =>
      rw [hget] at hi
      have ha : a = acc := Result.ok_injective hi
      subst ha
      have hlist : ([acc2] : List AspisX2.solana_account_info.AccountInfo)[i.val]? = some a := hget
      cases List.mem_singleton.mp (List.mem_of_getElem? hlist)
      exact hC2

/-! ## 5. Unconditional Structural Multi-Oracle SPL Campaign Non-Vacuity (`k = 2, Q = 0`) -/

/-- Unconditional structural `k = 2, Q = 0` multi-oracle SPL campaign non-vacuity (zero terminal
SDK equations): exhibits a concrete `k = 2, Q = 0` campaign over an initialized SPL vault
satisfying EVERY hypothesis of `spl_debits_backed_unaided` and `spl_debits_backed_unaided_with_kappa`. -/
theorem spl_debits_campaign_nonvacuous_k2
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (pool token system vaultKey mint pda : solana_pubkey.Pubkey)
    (systemId : AspisX2.solana_sdk_ids.system_program.id = .ok system)
    (hSysNeTok : system ≠ token)
    (initAcc : AspisX2.account_write.AccountCopyV1)
    (hInitAcc : Initial11 token mint pda initAcc)
    (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
    (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6)
    (c0 : EntryContext)
    (g : Bytes → State) :
    let s0 : AspisX2.PhysicalAccountState := fun _ => initAcc
    let adv : Adversary Bytes State EntryContext := fun _ _ => .done c0
    (∀ _H : Bytes → State, SolvencyConclusion4 pool token vaultKey [[], []] s0 s0) ∧
    e2eSplDebitsFailureMass D d pool token vaultKey adv 2
      (fun _ => [[], []]) (fun _ => s0) (fun _ => s0) g ≤
      ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 ∧
    e2eSplDebitsFailureMass D d pool token vaultKey adv 2
      (fun _ => [[], []]) (fun _ => s0) (fun _ => s0) g ≤
      ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (0 + 2 * 1111) := by
  intro s0 adv
  let txNoop : ObservedTransaction13 :=
    ({ instructions := []
       before := s0
       entry := s0
       tentative := s0
       rolledBack := s0
       committed := true }, [])
  have hk : 1 ≤ 2 := by decide
  have hBudget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H 2 [] [] ≤ 0 := by
    intro H V
    simp [ownReads, adv, AspisV8R19.MemoizedProgramLaw.eval]
  have hPre : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system txNoop.1 :=
    ⟨systemId, fun _ => ⟨rfl, Or.inl rfl⟩⟩
  have hNoopCls : ∀ H c,
      OracleSplTxClass dc lc cells lamports H pool token vaultKey initAcc txNoop [] c := by
    intro H c
    exact OracleSplTxClass.foreign system rfl rfl (Thread21.nil s0) rfl hPre hSysNeTok
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      writes exec (fun _ h => by cases h) (fun _ h => by cases h)
  have hAligned : ∀ H, SplCampaignAligned dc lc cells lamports H pool token vaultKey initAcc
      [txNoop, txNoop] [[], []] (campaignRuns D d adv 2 H) := by
    intro H
    refine ⟨rfl, ?_⟩
    unfold campaignRuns shadow
    simp only [adv, AspisV8R19.MemoizedProgramLaw.eval, List.zip_cons_cons, List.zip_nil_right]
    exact List.Forall₂.cons (hNoopCls H c0) (List.Forall₂.cons (hNoopCls H c0) List.Forall₂.nil)
  have hAbs := spl_debits_backed_unaided
    D d ContractAny ContractReserve dc lc cells lamports
    pool token vaultKey mint pda (fun _ => initAcc) adv 2 0 hk hBudget
    (fun _ => [txNoop, txNoop]) (fun _ => [[], []]) (fun _ => s0) (fun _ => s0)
    (fun _ => hInitAcc) (fun _ => rfl) (fun _ => ⟨rfl, ⟨rfl, rfl⟩⟩) hAligned g
  have hKap := spl_debits_backed_unaided_with_kappa
    D d ContractAny ContractReserve dc lc cells lamports
    pool token vaultKey mint pda (fun _ => initAcc) adv 2 0 hk hBudget
    (fun _ => [txNoop, txNoop]) (fun _ => [[], []]) (fun _ => s0) (fun _ => s0)
    (fun _ => hInitAcc) (fun _ => rfl) (fun _ => ⟨rfl, ⟨rfl, rfl⟩⟩) hAligned g
  exact ⟨hAbs.1, hAbs.2, hKap.2⟩

/-! ## 6. Active-Debit Two-Balance Multi-Oracle SPL Campaign Non-Vacuity (`k = 2, Q = 0`, `b2 < b1 < b0`) -/

/-- Exact SPL vault token-balance drop for any host-parametric 18-account SPL withdrawal:
proves directly from `WithdrawAntecedent18H` that `vaultAmount1 (root.pre (a 12).key) = some aBase`,
`vaultAmount1 (root.post (a 12).key) = some aEnd`, `aEnd + debit = aBase`, and `0 < debit` (hence
`aEnd < aBase`, strictly decreasing across the transaction). -/
theorem withdraw_with_host_exact_balance_drop
    (vRt : AspisX2.pair_forest_dispatch.PairForestVerifierRuntimeV1 Unit)
    (pool token : solana_pubkey.Pubkey)
    (a : Fin 18 → AspisX2.solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : AspisX2.solana_rent.Rent)
    (runtime runtimeOut : AspisX2.processor.SolanaPoolCpiRuntimeV1)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (root : Execution21) (entryIx : AspisX2.solana_instruction.Instruction)
    (depth top : Usize) (n : Nat)
    (h : WithdrawAntecedent18H vRt pool token a data slot rent runtime runtimeOut
      cells lamports root entryIx depth top n) :
    ∃ aBase aEnd debit : Nat,
      vaultAmount1 (root.pre (a 12).key) = some aBase ∧
      vaultAmount1 (root.post (a 12).key) = some aEnd ∧
      debits16 pool token (a 12).key (scopedReceipts16 token [] root) = debit ∧
      0 < debit ∧
      aEnd + debit = aBase ∧
      aEnd < aBase := by
  have hL1 := withdraw_layer1_with_host25 vRt pool token a data slot rent runtime runtimeOut
    cells lamports root entryIx depth top n h
  obtain ⟨hPhys, _, inputs, header, marker, plan, verified, dispatch, append, pub, masterBytes,
    hSrc, _, hProg, _, _, _, _, _, hPos, _, hOp, hRec, _, _, _, _, _, _, _, hVerCon, _, _⟩ := hL1
  have hSites := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hDiff : pool ≠ token := h.2.2.2.1
  have hVerPool : (a 9).key ≠ pool := h.2.2.2.2.1
  have hVerTok : (a 9).key ≠ token := h.2.2.2.2.2.1
  have hInj : Function.Injective (fun i : Fin 18 => (a i).key) := h.2.2.2.2.2.2.1
  have hNe13 : (a 12).key ≠ (a 13).key := fun heq => absurd (hInj heq) (by decide)
  obtain ⟨b, v, c, w1, w2, w3, w4, tokenBody, ix, _, hEntryProg, _, hShape, _, _, _, _, _, _⟩ :=
    hSites inputs header marker plan verified dispatch append hSrc
  have hSel : dispatch.selected_verifier = (a 9).key := hVerCon.1
  have hFrames := hPhys.2.2.1
  have hEffects := hPhys.2.2.2.2.1
  have hDebEq : debits16 pool token (a 12).key (scopedReceipts16 token [] root) = plan.amount.val := by
    rw [hRec]
    unfold debits16
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact contribution4_pool_debit_eq pool token (a 12).key (a 13).key plan.instruction
      plan.amount.val hProg hNe13 hOp
  rw [hShape] at hFrames hEffects ⊢
  simp [Frames4, AspisRefine.BorrowFix18.Body18, hEntryProg, hProg,
    AspisRefine.BorrowFix18.VerifierInstruction18, hSel, hDiff, hVerPool, hVerTok] at hFrames
  simp [TokenEffects4, AspisRefine.BorrowFix18.Body18, hEntryProg, hProg,
    AspisRefine.BorrowFix18.VerifierInstruction18, hSel, hDiff, hVerPool, hVerTok] at hEffects
  obtain ⟨hVerFrame, hW1, hW2, hW3, hW4⟩ := hFrames
  obtain ⟨_, _, op, hOp', hRaw⟩ := hEffects
  have hOpEq : op = .transfer (a 12).key (a 13).key plan.amount.val :=
    Option.some.inj (hOp'.symm.trans hOp)
  subst hOpEq
  obtain ⟨aBase, haBase, _, aEnd, haEnd, _, hEq, _⟩ := hRaw
  have hMov : movement3 (a 12).key (.transfer (a 12).key (a 13).key plan.amount.val) =
      (0, plan.amount.val) := by
    simp [movement3, hNe13, Ne.symm hNe13]
  rw [hMov] at hEq
  have hPreData : (v (a 12).key).copied_data = (b (a 12).key).copied_data := hVerFrame
  have hPostData : (w4 (a 12).key).copied_data = (c (a 12).key).copied_data := by
    rw [hW4, hW3, hW2, hW1]
  have hPreAmt : vaultAmount1 (b (a 12).key) = some aBase := by
    unfold vaultAmount1 at haBase ⊢
    rw [← hPreData]; exact haBase
  have hPostAmt : vaultAmount1 (w4 (a 12).key) = some aEnd := by
    unfold vaultAmount1 at haEnd ⊢
    rw [hPostData]; exact haEnd
  refine ⟨aBase, aEnd, plan.amount.val, ?_, ?_, ?_, hPos, by omega, by omega⟩
  · simpa [Execution21.pre] using hPreAmt
  · simpa [Execution21.post] using hPostAmt
  · rw [← hShape]; exact hDebEq

/-- **Active-Debit Two-Balance Non-Vacuity Theorem for Multi-Oracle SPL (`spl_debits_backed_unaided`
and `spl_debits_backed_unaided_with_kappa`)**:
Relative to two consecutive host-parametric SPL withdrawal roots `root1`, `root2` at one oracle
`H_0` sharing ONE global carried-cell pair `(cells, lamports)` and ONE SPL vault `vaultKey` with
exact sequential threading `root2.pre = root1.post` (zero extra assumption that the two balances
differ — strict decrease `b2 < b1 < b0` is PROVED from `withdraw_with_host_exact_balance_drop`!):
exhibits a concrete `k = 2, Q = 0` multi-oracle SPL campaign `(adv, c1, c2, ts, observations,
before, after)` satisfying EVERY hypothesis of `spl_debits_backed_unaided` and
`spl_debits_backed_unaided_with_kappa` simultaneously, and proves:
1. At `H_0`, BOTH transactions commit as active `splWithdraw` debits with strictly positive debits
   `0 < debit1` and `0 < debit2`;
2. The SPL vault executes across TWO DISTINCT entry balances (`b0 ≠ b1`, in fact `b2 < b1 < b0`
   with `b1 + debit1 = b0` and `b2 + debit2 = b1`);
3. At `H_0`, BOTH verifier submissions genuinely accept (`rustVerdict H_0 c1 = true ∧ rustVerdict H_0 c2 = true`);
4. Deterministic SPL vault conservation (`SolvencyConclusion4`) holds for EVERY `H : Bytes → State`;
5. BOTH probabilistic bounds (`≤ (0 + 2) / 2^100` absorbed AND
   `≤ (0 + 2) / 2^100 + kappa (0 + 2 * 1111)` unabsorbed) hold directly by instantiating the two
   multi-oracle SPL headline theorems. -/
theorem spl_debits_backed_unaided_active_nonvacuous
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (cells : AspisX2.PoolCellBytes) (lamports : AspisX2.PoolCellLamports)
    (pool token system vaultKey mint pda : solana_pubkey.Pubkey)
    (H_0 : Bytes → State)
    -- Shared runtime/token execution rows
    (writes : AspisRefine.Pool.VaultCons.Trace6.Writes6)
    (exec : AspisRefine.Pool.VaultCons.Trace6.Exec6)
    (rowF : AspisContracts.SPL_LEGACY_EXEC21.frozenRefuses49 exec token)
    (spl : AspisContracts.SPL_LEGACY_EXEC21.tag12Packs47 exec token)
    (systemId : AspisX2.solana_sdk_ids.system_program.id = .ok system)
    (systemTokenRow : AspisContracts.SdkConstant.poolSystemTokenDistinct)
    -- Concrete SPL Transaction 1 (at H_0, vault balance b0 -> b1 < b0)
    (a1 : Fin 18 → AspisX2.solana_account_info.AccountInfo)
    (wire1 : Slice U8) (slot1 : U64) (rent1 : AspisX2.solana_rent.Rent)
    (rt1 : AspisX2.processor.SolanaPoolCpiRuntimeV1)
    (rest1 : AspisX2.PhysicalAccountState)
    (dispatch1 : AspisX2.pair_forest_dispatch.PlannedPairForestDispatchV1)
    (plan1 : AspisX2.vault.LegacyWithdrawalTransferPlanV1)
    (verified1 : AspisX2.pair_forest.TerminalVerifiedV1)
    (marker1 : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
    (append1 : AspisX2.history.RootPageAppendOneV1)
    (v1 dst1 : AspisX2.account_write.AccountCopyV1) (n1 : Nat)
    (hVault1 : (a1 12).key = vaultKey)
    (ant1 : WithdrawAntecedent18wH (oracleVerifierRuntime dc lc H_0) pool token a1 wire1 slot1
      rent1 rt1 rt1 cells lamports
      (WitnessRoot22 pool a1 wire1 cells lamports rest1 dispatch1 plan1 verified1 marker1 append1 v1 dst1)
      (AspisRefine.BorrowFix22.EntryInstruction22 pool a1 wire1) 1#usize 1#usize n1)
    (trace1 : AspisRefine.Pool.VaultCons.Trace6.Raw6 writes exec
      (WitnessRoot22 pool a1 wire1 cells lamports rest1 dispatch1 plan1 verified1 marker1 append1 v1 dst1))
    (rules1 : PoolRules45 token pool
      (WitnessRoot22 pool a1 wire1 cells lamports rest1 dispatch1 plan1 verified1 marker1 append1 v1 dst1))
    (selected1 : dispatch1.selected_verifier = (a1 9).key)
    (planProgram1 : plan1.instruction.program_id = token)
    -- Concrete SPL Transaction 2 (at H_0, vault balance b1 -> b2 < b1, chained to root1.post)
    (a2 : Fin 18 → AspisX2.solana_account_info.AccountInfo)
    (wire2 : Slice U8) (slot2 : U64) (rent2 : AspisX2.solana_rent.Rent)
    (rt2 : AspisX2.processor.SolanaPoolCpiRuntimeV1)
    (rest2 : AspisX2.PhysicalAccountState)
    (dispatch2 : AspisX2.pair_forest_dispatch.PlannedPairForestDispatchV1)
    (plan2 : AspisX2.vault.LegacyWithdrawalTransferPlanV1)
    (verified2 : AspisX2.pair_forest.TerminalVerifiedV1)
    (marker2 : AspisX2.nullifier.PlannedPairForestNullifierMarkerV1)
    (append2 : AspisX2.history.RootPageAppendOneV1)
    (v2 dst2 : AspisX2.account_write.AccountCopyV1) (n2 : Nat)
    (hVault2 : (a2 12).key = vaultKey)
    (ant2 : WithdrawAntecedent18wH (oracleVerifierRuntime dc lc H_0) pool token a2 wire2 slot2
      rent2 rt2 rt2 cells lamports
      (WitnessRoot22 pool a2 wire2 cells lamports rest2 dispatch2 plan2 verified2 marker2 append2 v2 dst2)
      (AspisRefine.BorrowFix22.EntryInstruction22 pool a2 wire2) 1#usize 1#usize n2)
    (trace2 : AspisRefine.Pool.VaultCons.Trace6.Raw6 writes exec
      (WitnessRoot22 pool a2 wire2 cells lamports rest2 dispatch2 plan2 verified2 marker2 append2 v2 dst2))
    (rules2 : PoolRules45 token pool
      (WitnessRoot22 pool a2 wire2 cells lamports rest2 dispatch2 plan2 verified2 marker2 append2 v2 dst2))
    (selected2 : dispatch2.selected_verifier = (a2 9).key)
    (planProgram2 : plan2.instruction.program_id = token)
    -- Sequential state link & vault initialization
    (hChain :
      (WitnessRoot22 pool a2 wire2 cells lamports rest2 dispatch2 plan2 verified2 marker2 append2 v2 dst2).pre =
      (WitnessRoot22 pool a1 wire1 cells lamports rest1 dispatch1 plan1 verified1 marker1 append1 v1 dst1).post)
    (init0 : Initial11 token mint pda
      ((WitnessRoot22 pool a1 wire1 cells lamports rest1 dispatch1 plan1 verified1 marker1 append1 v1 dst1).pre vaultKey))
    (g : Bytes → State) :
    let root1 := WitnessRoot22 pool a1 wire1 cells lamports rest1 dispatch1 plan1 verified1 marker1 append1 v1 dst1
    let root2 := WitnessRoot22 pool a2 wire2 cells lamports rest2 dispatch2 plan2 verified2 marker2 append2 v2 dst2
    let rss1 := Rss42 token root1
    let rss2 := Rss42 token root2
    ∃ (adv : Adversary Bytes State EntryContext)
      (c1 c2 : EntryContext)
      (ts : (Bytes → State) → List ObservedTransaction13)
      (observations : (Bytes → State) → Observations1)
      (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
      (b0 b1 b2 debit1 debit2 : Nat),
      -- Non-trivial active-debit two-balance witness at H_0:
      observations H_0 = [rss1, rss2] ∧
      vaultAmount1 (before H_0 vaultKey) = some b0 ∧
      vaultAmount1 (root2.pre vaultKey) = some b1 ∧
      vaultAmount1 (after H_0 vaultKey) = some b2 ∧
      0 < debit1 ∧ 0 < debit2 ∧
      debits16 pool token vaultKey rss1.flatten = debit1 ∧
      debits16 pool token vaultKey rss2.flatten = debit2 ∧
      b1 + debit1 = b0 ∧ b2 + debit2 = b1 ∧
      b2 < b1 ∧ b1 < b0 ∧ b0 ≠ b1 ∧
      rustVerdict H_0 c1 = true ∧
      rustVerdict H_0 c2 = true ∧
      -- Direct instantiation of BOTH multi-oracle SPL headline theorems:
      (∀ H, SolvencyConclusion4 pool token vaultKey (observations H) (before H) (after H)) ∧
      e2eSplDebitsFailureMass D d pool token vaultKey adv 2 observations before after g ≤
        ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 ∧
      e2eSplDebitsFailureMass D d pool token vaultKey adv 2 observations before after g ≤
        ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (0 + 2 * 1111) := by
  intro root1 root2 rss1 rss2
  have hFull1 := full_of_weak_with_host18 rowF trace1 ant1
  have hFull2 := full_of_weak_with_host18 rowF trace2 ant2
  have hEntry1 := hFull1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hEntry2 := hFull2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [← oracleTerminalHost_eq_hostOfVerifierRuntime] at hEntry1 hEntry2
  -- Extract exact verifier EntryContexts c1, c2 and prove rustVerdict = true at H_0
  obtain ⟨c1, hCall1⟩ := oracleTerminalHost_extracts_entry
    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    dc lc H_0 pool (AspisRefine.BorrowFix18.Entry18 a1) wire1 slot1 rent1 rt1 rt1 () () hEntry1
  obtain ⟨c2, hCall2⟩ := oracleTerminalHost_extracts_entry
    AspisX2.processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
    dc lc H_0 pool (AspisRefine.BorrowFix18.Entry18 a2) wire2 slot2 rent2 rt2 rt2 () () hEntry2
  have hVerd1 : rustVerdict H_0 c1 = true := by
    obtain ⟨_, _, bytes1, _, _, _, hStage1⟩ := hCall1
    exact (stage2_entry_ok_rustVerdict_true D d ContractAny H_0 c1 bytes1 hStage1).1
  have hVerd2 : rustVerdict H_0 c2 = true := by
    obtain ⟨_, _, bytes2, _, _, _, hStage2⟩ := hCall2
    exact (stage2_entry_ok_rustVerdict_true D d ContractAny H_0 c2 bytes2 hStage2).1
  -- Exact balance drops and debits16 for tx1 and tx2 (proving two distinct entry balances b0 ≠ b1!)
  obtain ⟨b0, b1, debit1, hb0, hb1_post, hDeb1_raw, hPos1, hEq1, hLt1⟩ :=
    withdraw_with_host_exact_balance_drop (oracleVerifierRuntime dc lc H_0) pool token a1 wire1
      slot1 rent1 rt1 rt1 cells lamports root1
      (AspisRefine.BorrowFix22.EntryInstruction22 pool a1 wire1) 1#usize 1#usize n1 hFull1
  obtain ⟨b1', b2, debit2, hb1_pre, hb2, hDeb2_raw, hPos2, hEq2, hLt2⟩ :=
    withdraw_with_host_exact_balance_drop (oracleVerifierRuntime dc lc H_0) pool token a2 wire2
      slot2 rent2 rt2 rt2 cells lamports root2
      (AspisRefine.BorrowFix22.EntryInstruction22 pool a2 wire2) 1#usize 1#usize n2 hFull2
  rw [hVault1] at hb0 hb1_post hDeb1_raw
  rw [hVault2] at hb1_pre hb2 hDeb2_raw
  have hb1Eq : b1' = b1 := Option.some.inj (by rw [← hb1_pre, hChain, hb1_post])
  rw [hb1Eq] at hb1_pre hEq2 hLt2
  have hDeb1 : debits16 pool token vaultKey rss1.flatten = debit1 := by
    simpa [rss1, Rss42] using hDeb1_raw
  have hDeb2 : debits16 pool token vaultKey rss2.flatten = debit2 := by
    simpa [rss2, Rss42] using hDeb2_raw
  -- Build concrete transactions tx1, tx2 (active at H_0) and txNoop (at H ≠ H_0)
  have tokenId1 : AspisX2.vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token :=
    hFull1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSysNeTok : system ≠ token := systemTokenRow system token systemId tokenId1
  have hVerNotPool1 : dispatch1.selected_verifier ≠ pool := by
    rw [selected1]; exact hFull1.2.2.2.2.1
  have hVerNotPool2 : dispatch2.selected_verifier ≠ pool := by
    rw [selected2]; exact hFull2.2.2.2.2.1
  have hProgDiff : pool ≠ token := hFull1.2.2.2.1
  have hTokNotPool1 : plan1.instruction.program_id ≠ pool := by
    rw [planProgram1]; exact fun h => hProgDiff h.symm
  have hTokNotPool2 : plan2.instruction.program_id ≠ pool := by
    rw [planProgram2]; exact fun h => hProgDiff h.symm
  let tx1 : ObservedTransaction13 := TxOf42 root1 root1.pre
  let tx2 : ObservedTransaction13 := TxOf42 root2 root2.pre
  let txNoop : ObservedTransaction13 :=
    ({ instructions := []
       before := root1.pre
       entry := root1.pre
       tentative := root1.pre
       rolledBack := root1.pre
       committed := true }, [])
  have hPre1 : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system tx1.1 :=
    ⟨systemId, fun _ => ⟨rfl, Or.inl rfl⟩⟩
  have hPre2 : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system tx2.1 :=
    ⟨systemId, fun _ => ⟨rfl, Or.inl rfl⟩⟩
  have hPreNoop : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system txNoop.1 :=
    ⟨systemId, fun _ => ⟨rfl, Or.inl rfl⟩⟩
  let f1 : TxFacts41 pool token system root1 tx1 rss1 :=
    txFacts42 pool token system root1 root1.pre hSysNeTok hPre1
      (poolCalls_withdrawRoot42 pool a1 wire1 cells lamports rest1 dispatch1 plan1 verified1 marker1
        append1 v1 dst1 hVerNotPool1 hTokNotPool1)
  let f2 : TxFacts41 pool token system root2 tx2 rss2 :=
    txFacts42 pool token system root2 root2.pre hSysNeTok hPre2
      (poolCalls_withdrawRoot42 pool a2 wire2 cells lamports rest2 dispatch2 plan2 verified2 marker2
        append2 v2 dst2 hVerNotPool2 hTokNotPool2)
  -- Concrete 2-round zero-query adversary submitting c1 then c2
  let adv : Adversary Bytes State EntryContext := fun _ hist =>
    match hist with
    | [] => .done c1
    | _ => .done c2
  let ts : (Bytes → State) → List ObservedTransaction13 := fun H =>
    if H = H_0 then [tx1, tx2] else [txNoop, txNoop]
  let observations : (Bytes → State) → Observations1 := fun H =>
    if H = H_0 then [rss1, rss2] else [[], []]
  let before : (Bytes → State) → AspisX2.PhysicalAccountState := fun _ => root1.pre
  let after : (Bytes → State) → AspisX2.PhysicalAccountState := fun H =>
    if H = H_0 then root2.post else root1.pre
  have hk : 1 ≤ 2 := by decide
  have hBudget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H 2 [] [] ≤ 0 := by
    intro H V
    simp [ownReads, adv, AspisV8R19.MemoizedProgramLaw.eval]
  have hThread : ∀ H, Transactions13 (ts H) (before H) (after H) := by
    intro H
    by_cases hH : H = H_0
    · simp only [ts, before, after, hH, ite_true]
      exact ⟨rfl, ⟨hChain, rfl⟩⟩
    · simp only [ts, before, after, hH, ite_false]
      exact ⟨rfl, ⟨rfl, rfl⟩⟩
  have hNoopCls : ∀ H c,
      OracleSplTxClass dc lc cells lamports H pool token vaultKey (root1.pre vaultKey) txNoop [] c := by
    intro H c
    exact OracleSplTxClass.foreign system rfl rfl (Thread21.nil root1.pre) rfl hPreNoop hSysNeTok
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
      writes exec (fun _ h => by cases h) (fun _ h => by cases h)
  have hAligned : ∀ H,
      SplCampaignAligned dc lc cells lamports H pool token vaultKey (root1.pre vaultKey)
        (ts H) (observations H) (campaignRuns D d adv 2 H) := by
    intro H
    by_cases hH : H = H_0
    · subst hH
      refine ⟨by simp [ts, observations], ?_⟩
      simp only [ts, observations, ite_true]
      unfold campaignRuns shadow
      simp only [adv, AspisV8R19.MemoizedProgramLaw.eval, List.zip_cons_cons, List.zip_nil_right]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact OracleSplTxClass.splWithdraw a1 wire1 slot1 rent1 rt1 rt1 root1
          (AspisRefine.BorrowFix22.EntryInstruction22 pool a1 wire1) 1#usize 1#usize n1 system
          ant1 hCall1 f1 hVault1 writes exec rowF trace1 rules1 spl
      · exact OracleSplTxClass.splWithdraw a2 wire2 slot2 rent2 rt2 rt2 root2
          (AspisRefine.BorrowFix22.EntryInstruction22 pool a2 wire2) 1#usize 1#usize n2 system
          ant2 hCall2 f2 hVault2 writes exec rowF trace2 rules2 spl
    · refine ⟨by simp [ts, observations, hH], ?_⟩
      simp only [ts, observations, hH, ite_false]
      unfold campaignRuns shadow
      simp only [adv, AspisV8R19.MemoizedProgramLaw.eval, List.zip_cons_cons, List.zip_nil_right]
      exact List.Forall₂.cons (hNoopCls H c1) (List.Forall₂.cons (hNoopCls H c2) List.Forall₂.nil)
  have hAbs := spl_debits_backed_unaided
    D d ContractAny ContractReserve dc lc cells lamports
    pool token vaultKey mint pda (fun _ => root1.pre vaultKey) adv 2 0 hk hBudget
    ts observations before after (fun _ => init0) (fun _ => rfl) hThread hAligned g
  have hKap := spl_debits_backed_unaided_with_kappa
    D d ContractAny ContractReserve dc lc cells lamports
    pool token vaultKey mint pda (fun _ => root1.pre vaultKey) adv 2 0 hk hBudget
    ts observations before after (fun _ => init0) (fun _ => rfl) hThread hAligned g
  refine ⟨adv, c1, c2, ts, observations, before, after, b0, b1, b2, debit1, debit2,
    by simp [observations],
    hb0, hb1_pre, by simpa [after] using hb2,
    hPos1, hPos2, hDeb1, hDeb2, hEq1, hEq2, hLt2, hLt1, by omega,
    hVerd1, hVerd2, hAbs.1, hAbs.2, hKap.2⟩

-- Full axiom audit across every proved theorem in proofs/end-to-end/
#print axioms AspisE2E.CodecBridge.request_pool_encode_verifier_decode
#print axioms AspisE2E.CodecBridge.pool_encode_verifier_decode_eq

#print axioms AspisE2E.Verifier.rust_campaign_soundness_strict_d4
#print axioms AspisE2E.Verifier.not_rustFails_extracts_valid
#print axioms AspisE2E.Verifier.emitted_withdrawal_decoded_eq
#print axioms AspisE2E.Verifier.emitted_transfer_decoded_eq
#print axioms AspisE2E.Verifier.withdrawal_witness_matches_emitted

#print axioms AspisE2E.Custody.callerInputs_validate_eq
#print axioms AspisE2E.Custody.runContext19_rustVerdict_true
#print axioms AspisE2E.Custody.runContext19_callerImage
#print axioms AspisE2E.Custody.runContext19_verifier_withdrawal_witness
#print axioms AspisE2E.Custody.runContext19_pool_withdrawal_witness
#print axioms AspisE2E.Custody.spl_withdrawal_handler_and_layer1
#print axioms AspisE2E.Custody.spl_fee_withdrawal_handler_and_layer1
#print axioms AspisE2E.Custody.spl_sequence_debits_backed_single_world

#print axioms AspisE2E.NativeJoin.oracleVerifier_eq_stage2_owned_at_Hreal
#print axioms AspisE2E.NativeJoin.terminal_entrypoint_verify_call
#print axioms AspisE2E.NativeJoin.oracleTerminalHost_extracts_entry
#print axioms AspisE2E.NativeJoin.stage2_entry_ok_rustVerdict_true
#print axioms AspisE2E.NativeJoin.transfer_witness_matches_emitted
#print axioms AspisE2E.NativeJoin.stage2_entry_verifier_witness
#print axioms AspisE2E.NativeJoin.oracle_call_request_matches_pool
#print axioms AspisE2E.NativeJoin.old_hBeforeSync_inconsistent_two_balances
#print axioms AspisE2E.NativeJoin.carried_lamports_changing_balance_consistent
#print axioms AspisE2E.NativeJoin.oracle_native_sequence_solvency_additive
#print axioms AspisE2E.NativeJoin.oracle_step_backed_of_not_rustFails
#print axioms AspisE2E.NativeJoin.native_debits_backed_unaided
#print axioms AspisE2E.NativeJoin.native_debits_backed_unaided_with_kappa
#print axioms AspisE2E.NativeJoin.spl_host_parametricity_verifier_half

#print axioms AspisE2E.Audit.native_debits_campaign_nonvacuous_k2
#print axioms AspisE2E.Audit.native_debits_backed_unaided_active_nonvacuous
#print axioms AspisE2E.Audit.spl_sequence_debits_backed_single_world_nonvacuous

-- Second pass (SPL host-parametricity & multi-oracle SPL campaign join)
#print axioms AspisE2E.SplHost.host_dispatch_with_runtime
#print axioms AspisE2E.SplHost.verifier_return_with_runtime
#print axioms AspisE2E.SplHost.source_sites_unique_with_host18
#print axioms AspisE2E.SplHost.source_sites_unique_with_host19
#print axioms AspisE2E.SplHost.full_of_weak_with_host18
#print axioms AspisE2E.SplHost.withdraw_layer1_with_host25
#print axioms AspisE2E.SplHost.withdraw_step_with_host58
#print axioms AspisE2E.SplHost.full_of_weak_with_host19
#print axioms AspisE2E.SplHost.withdraw_fee_layer1_with_host30
#print axioms AspisE2E.SplHost.fee_step_with_host58
#print axioms AspisE2E.SplHost.sequence_solvency_with_host58
#print axioms AspisE2E.SplHost.txClass_with_host_debit_or_terminal
#print axioms AspisE2E.SplHost.spl_host_parametricity_pool_half

#print axioms AspisE2E.SplJoin.oracleTerminalHost_eq_hostOfVerifierRuntime
#print axioms AspisE2E.SplJoin.spl_host_parametricity_closed
#print axioms AspisE2E.SplJoin.oracle_spl_sequence_solvency
#print axioms AspisE2E.SplJoin.oracle_spl_step_backed_of_not_rustFails
#print axioms AspisE2E.SplJoin.spl_debits_failure_le_rustCampaignMass
#print axioms AspisE2E.SplJoin.spl_debits_backed_unaided_relative
#print axioms AspisE2E.SplJoin.spl_debits_backed_unaided_with_kappa_relative
#print axioms AspisE2E.SplJoin.spl_debits_backed_unaided
#print axioms AspisE2E.SplJoin.spl_debits_backed_unaided_with_kappa

#print axioms AspisE2E.Audit.spl_carried_data_changing_balance_consistent
#print axioms AspisE2E.Audit.spl_debits_campaign_nonvacuous_k2
#print axioms AspisE2E.Audit.withdraw_with_host_exact_balance_drop
#print axioms AspisE2E.Audit.spl_debits_backed_unaided_active_nonvacuous

end AspisE2E.Audit
end
