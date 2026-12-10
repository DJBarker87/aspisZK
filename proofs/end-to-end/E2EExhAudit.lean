import E2ENativeExhaustedJoin
import E2ENativeWithdrawNonVacuity
import E2ENativeMultiIxSolvency
import E2EForeignPoolCpis
import E2ERuntimeFaithfulVaultEffect
import E2ENativeFaithfulJoin
import E2ENativeDepositNonVacuity

/-!
# E2EExhAudit — Axiom Audit and Structural Non-Vacuity for M-F1-9 Exhaustiveness (`proofs/end-to-end/`)

1. Proves `native_debits_exhausted_nonvacuous_k2`: instantiates
   `native_debits_backed_unaided_exhausted` and `native_debits_backed_unaided_exhausted_with_kappa`
   on a concrete `k = 2, Q = 0` Native SOL campaign (step 1: outside donation +5,000,000 lamports;
   step 2: aborted transaction rolled back to 5,890,880 lamports) using ONLY `RuntimeCampaignModel`
   (ZERO class-membership hypotheses!).
2. Emits `#print axioms` for every new theorem in `E2ENativeDispatchExhaustiveness`,
   `E2ENativeExhaustedJoin`, and `E2EExhAudit`.

Zero `sorry`, zero `native_decide`, zero new axioms, zero edits outside `proofs/end-to-end/`.
-/

set_option autoImplicit false
noncomputable section

namespace AspisE2E.ExhAudit

open Aeneas Aeneas.Std
open AspisRefine AspisRefine.Stage2 AspisRefine.Payment
open AspisRefine.NativeSol AspisRefine.Pool.VaultConfig.Sequence13
open AspisR1 OraclePortStoredExperimentC4
open FS FS2
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
open AspisBlitzRustCampW2 AspisBlitzRustConvW2
open AspisE2E.NativeJoin AspisE2E.Exhaustiveness

/-- Concrete structural non-vacuity check for `native_debits_backed_unaided_exhausted` and
`native_debits_backed_unaided_exhausted_with_kappa` using ONLY `RuntimeCampaignModel`
(no class-membership hypothesis). -/
theorem native_debits_exhausted_nonvacuous_k2
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (pkNe : PubkeyNeContract) (pkEq : PubkeyEqContract) (vecEmpty : VecIsEmptyContract)
    (program_id vaultKey : solana_pubkey.Pubkey)
    (emptyVec : alloc.vec.Vec U8) (hEmpty : emptyVec.deref.val = [])
    (c0 : EntryContext)
    (g : Bytes → State) :
    let s0 : AspisX2.PhysicalAccountState := fun _ =>
      { copied_owner := program_id, copied_lamports := 890880#u64, copied_data := emptyVec }
    let s1 : AspisX2.PhysicalAccountState := fun _ =>
      { copied_owner := program_id, copied_lamports := 5890880#u64, copied_data := emptyVec }
    let adv : Adversary Bytes State EntryContext := fun _ _ => .done c0
    (∃ deltas : (Bytes → State) → List (Nat × Nat),
      (∀ H : Bytes → State,
        NativeVaultShape program_id (s1 vaultKey) ∧
        890880 ≤ (s1 vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey (deltas H) s0 s1) ∧
      e2eNativeDebitsFailureMass D d program_id vaultKey 890880 adv 2
        deltas (fun _ => s0) (fun _ => s1) g ≤
        ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100) ∧
    (∃ deltas : (Bytes → State) → List (Nat × Nat),
      (∀ H : Bytes → State,
        NativeVaultShape program_id (s1 vaultKey) ∧
        890880 ≤ (s1 vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey (deltas H) s0 s1) ∧
      e2eNativeDebitsFailureMass D d program_id vaultKey 890880 adv 2
        deltas (fun _ => s0) (fun _ => s1) g ≤
        ((0 : ℚ) + (2 : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (0 + 2 * 1111)) := by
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
  have hInitShape : ∀ _ : Bytes → State, NativeVaultShape program_id (s0 vaultKey) :=
    fun _ => ⟨rfl, hEmpty⟩
  have hInitRent : ∀ _ : Bytes → State, 890880 ≤ (s0 vaultKey).copied_lamports.val :=
    fun _ => le_refl _
  have hThread : ∀ _ : Bytes → State, Transactions13 [tx1, tx2] s0 s1 :=
    fun _ => ⟨rfl, ⟨rfl, rfl⟩⟩
  have hNoPool1 : txNoCallTo program_id tx1.1 := fun _ he => by cases he
  have hOutside1 : RuntimeOutsideOwnership program_id vaultKey tx1 := by
    intro _ _ _ _ _
    refine ⟨rfl, hEmpty, ?_⟩
    show (890880#u64).val ≤ (5890880#u64).val
    decide
  have hRuntime : ∀ H, RuntimeCampaignModel H program_id vaultKey 890880
      [tx1, tx2] (campaignRuns D d adv 2 H) := by
    intro H
    unfold RuntimeCampaignModel campaignRuns shadow
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact {
        pkNe := pkNe, pkEq := pkEq, vecEmpty := vecEmpty,
        hRollback := fun h => (by cases h),
        hOutside := hOutside1,
        hPoolCall := fun _ hNotNo => absurd hNoPool1 hNotNo
      }
    · exact {
        pkNe := pkNe, pkEq := pkEq, vecEmpty := vecEmpty,
        hRollback := fun _ => rfl,
        hOutside := fun h => (by cases h),
        hPoolCall := fun h _ => (by cases h)
      }
  obtain ⟨deltas1, _, hDet1, hBound1⟩ := native_debits_backed_unaided_exhausted
    D d ContractAny ContractReserve program_id vaultKey 890880 hRentPos adv 2 0 hk hBudget
    (fun _ => [tx1, tx2]) (fun _ => s0) (fun _ => s1) hInitShape hInitRent hThread hRuntime g
  obtain ⟨deltas2, _, hDet2, hBound2⟩ := native_debits_backed_unaided_exhausted_with_kappa
    D d ContractAny ContractReserve program_id vaultKey 890880 hRentPos adv 2 0 hk hBudget
    (fun _ => [tx1, tx2]) (fun _ => s0) (fun _ => s1) hInitShape hInitRent hThread hRuntime g
  exact ⟨⟨deltas1, hDet1, hBound1⟩, ⟨deltas2, hDet2, hBound2⟩⟩

/-! ### `#print axioms` Audit for All M-F1-9 Theorems -/

#print axioms AspisE2E.Exhaustiveness.pubkey_eq_true_of_ne
#print axioms AspisE2E.Exhaustiveness.process_instruction_rejects_short
#print axioms AspisE2E.Exhaustiveness.dispatch_pool_instruction_exhaustive
#print axioms AspisE2E.Exhaustiveness.process_instruction_dispatch_exhaustive
#print axioms AspisE2E.Exhaustiveness.plan_native_vault_init_noop_when_owned
#print axioms AspisE2E.Exhaustiveness.initialize_native_vault_account_noop_of_initialized
#print axioms AspisE2E.Exhaustiveness.require_payer_and_system_program_spec
#print axioms AspisE2E.Exhaustiveness.plan_fresh_program_pda_owned_len
#print axioms AspisE2E.Exhaustiveness.initialize_handler_vault_effect
#print axioms AspisE2E.Exhaustiveness.checkpoint_handler_vault_effect
#print axioms AspisE2E.Exhaustiveness.deposit_handler_cases_exhaustive
#print axioms AspisE2E.Exhaustiveness.load_terminal_inputs_fields
#print axioms AspisE2E.Exhaustiveness.prepare_terminal_marker_plans_with_layout
#print axioms AspisE2E.Exhaustiveness.terminal_entrypoint_stages_with_layout
#print axioms AspisE2E.Exhaustiveness.terminal_handler_cases_exhaustive
#print axioms AspisE2E.Exhaustiveness.terminal_v1_to_with_host
#print axioms AspisE2E.Exhaustiveness.process_instruction_native_vault_exhaustive
#print axioms AspisE2E.Exhaustiveness.nativeObserved_withdraw_hAfter_unsatisfiable
#print axioms AspisE2E.Exhaustiveness.nativeObserved_withdrawFee_hAfter_unsatisfiable
#print axioms AspisE2E.Exhaustiveness.hasPoolMagic_eq
#print axioms AspisE2E.Exhaustiveness.slice_u8_eq_decide
#print axioms AspisE2E.Exhaustiveness.deposit_forward_run_unique
#print axioms AspisE2E.Exhaustiveness.deposit_entrypoint_forward_run_layer1
#print axioms AspisE2E.Exhaustiveness.vault_projected_layer2_all_kinds_additive
#print axioms AspisE2E.Exhaustiveness.vault_projected_sequence_solvency_additive
#print axioms AspisE2E.Exhaustiveness.pool_call_exhaustiveness_vault_projected
#print axioms AspisE2E.Exhaustiveness.pool_call_vault_changed_exhaustiveness
#print axioms AspisE2E.Exhaustiveness.tx_exhaustiveness_vault_projected
#print axioms AspisE2E.Exhaustiveness.tx_exhaustiveness_oracle_projected
#print axioms AspisE2E.Exhaustiveness.vault_projected_step_backed_of_not_rustFails
#print axioms AspisE2E.Exhaustiveness.native_debits_backed_unaided_exhausted
#print axioms AspisE2E.Exhaustiveness.native_debits_backed_unaided_exhausted_with_kappa
#print axioms AspisE2E.ExhAudit.native_debits_exhausted_nonvacuous_k2
#print axioms AspisE2E.Exhaustiveness.unique_fifteen
#print axioms AspisE2E.Exhaustiveness.layout_native_withdraw15
#print axioms AspisE2E.Exhaustiveness.native_withdraw15_plan_and_settle
#print axioms AspisE2E.Exhaustiveness.terminal_entry_native_withdraw15
#print axioms AspisE2E.Exhaustiveness.vault_projected_nativeWithdraw_nonvacuous_real15
#print axioms AspisE2E.Exhaustiveness.vecEmpty_of_stdlib
#print axioms AspisE2E.Exhaustiveness.process_instruction_native_withdraw15
#print axioms AspisE2E.Exhaustiveness.runtime_tx_model_nativeWithdraw_nonvacuous_real15
#print axioms AspisE2E.Exhaustiveness.native_debits_backed_unaided_exhausted_nonvacuous_real15
#print axioms AspisE2E.Exhaustiveness.ix_list_solvency_additive
#print axioms AspisE2E.Exhaustiveness.multiIx_tx_solvency_additive
#print axioms AspisE2E.Exhaustiveness.multiIx_sequence_solvency_additive
#print axioms AspisE2E.Exhaustiveness.ix_exhaustiveness_vault_projected
#print axioms AspisE2E.Exhaustiveness.multiIx_tx_exhaustiveness_vault_projected
#print axioms AspisE2E.Exhaustiveness.multiIx_sequence_solvency_from_runtime
#print axioms AspisE2E.Exhaustiveness.multiIx_two_vault_ops_in_one_tx_nonvacuous
#print axioms AspisRefine.Pool.InvocationEnv7.processTraceAt7_logged_writes_and_transfers_ok
#print axioms AspisE2E.ForeignPoolCpis.initialize_cpis_foreign
#print axioms AspisE2E.ForeignPoolCpis.checkpoint_cpis_foreign
#print axioms AspisE2E.ForeignPoolCpis.deposit_cpis_foreign
#print axioms AspisE2E.FaithfulVaultEffect.faithful33_before_sync
#print axioms AspisE2E.FaithfulVaultEffect.load_deposit_inputs_magic
#print axioms AspisE2E.FaithfulVaultEffect.plan_fresh_program_pda_ne_empty_vault
#print axioms AspisE2E.FaithfulVaultEffect.checkpointTrace_writes_ne_vault
#print axioms AspisE2E.FaithfulVaultEffect.depositTrace_writes_ne_vault
#print axioms AspisE2E.FaithfulVaultEffect.initializeTrace_writes_ne_vault
#print axioms AspisE2E.FaithfulVaultEffect.fold_foreign_preserves_vault_nondebiting
#print axioms AspisE2E.FaithfulVaultEffect.faithful33_withdraw_sync
#print axioms AspisE2E.FaithfulVaultEffect.faithful33_transfer_fee_sync
#print axioms AspisE2E.FaithfulVaultEffect.faithful33_withdraw_fee_sync
#print axioms AspisE2E.FaithfulVaultEffect.faithful33_deposit_nondebiting_without_readback
#print axioms AspisE2E.FaithfulVaultEffect.faithful33_deposit_sync
#print axioms AspisE2E.FaithfulVaultEffect.faithful33_disjoint_terminal_exact
#print axioms AspisE2E.FaithfulVaultEffect.faithful33_disjoint_nondebiting
#print axioms AspisE2E.FaithfulVaultEffect.runtimePoolVaultEffect33_of_faithful33
#print axioms AspisE2E.FaithfulJoin.vault_projected33_step_solvency_additive
#print axioms AspisE2E.FaithfulJoin.vault_projected33_sequence_solvency_additive
#print axioms AspisE2E.FaithfulJoin.vault_projected33_step_backed_of_not_rustFails
#print axioms AspisE2E.FaithfulJoin.pool_call_exhaustiveness_from_faithful33
#print axioms AspisE2E.FaithfulJoin.pool_call_oracle_exhaustiveness_from_faithful33
#print axioms AspisE2E.FaithfulJoin.native_debits_backed_unaided_exhausted_faithful
#print axioms AspisE2E.FaithfulJoin.native_debits_backed_unaided_exhausted_faithful_with_kappa
#print axioms AspisE2E.FaithfulJoin.native_debits_backed_unaided_exhausted_faithful_multiIx
#print axioms AspisE2E.FaithfulJoin.native_debits_backed_unaided_exhausted_faithful_multiIx_with_kappa
#print axioms AspisE2E.FaithfulJoin.native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_real15
#print axioms AspisE2E.DepositNonVacuity.load_deposit_inputs_len_ge4
#print axioms AspisE2E.DepositNonVacuity.load_terminal_inputs_magic
#print axioms AspisE2E.DepositNonVacuity.terminal_impossible_on_as8d
#print axioms AspisE2E.DepositNonVacuity.unique_six
#print axioms AspisE2E.DepositNonVacuity.entry6_nat_slice
#print axioms AspisE2E.DepositNonVacuity.exact_three_native6
#print axioms AspisE2E.DepositNonVacuity.exact_native_deposit_infos6
#print axioms AspisE2E.DepositNonVacuity.select_deposit_page_mode_same_page6
#print axioms AspisE2E.DepositNonVacuity.plan_deposit_transfer_native6
#print axioms AspisE2E.DepositNonVacuity.settle_deposit_transfer_native6
#print axioms AspisE2E.DepositNonVacuity.process_deposit_native6
#print axioms AspisE2E.DepositNonVacuity.process_instruction_native_deposit6
#print axioms AspisE2E.DepositNonVacuity.round4_unconstrained_readback_unsatisfiable
#print axioms AspisE2E.DepositNonVacuity.faithfulPoolVaultBundle_nonvacuous_deposit6
#print axioms AspisE2E.DepositNonVacuity.native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_deposit6
#print axioms AspisE2E.DepositNonVacuity.native_debits_backed_unaided_exhausted_faithful_nonvacuous_deposit6

end AspisE2E.ExhAudit
end
