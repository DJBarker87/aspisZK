import AspisWithdrawRegistryV2_25

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix25
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24
attribute [local instance] Classical.propDecidable

/-- The registered-verifier clause for either authentication branch. The deployment-immutable policy bit
selects the V2 branch (V2 registry entry in account 8); otherwise the V1 entry. -/
def RegisteredProgram25 (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (a : Fin 18 → solana_account_info.AccountInfo) (program : Array U8 32#usize) : Prop :=
  ((policy.flags &&& 2#u8) = 0#u8 ∧
    ∃ (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      entry.verifier_program = program) ∨
  ((policy.flags &&& 2#u8) ≠ 0#u8 ∧
    ∃ (entry : EntryValueV2_25) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v2 entryImage = .ok (.Ok entry) ∧
      entry.verifier_program = program)

open Lean Meta Elab Tactic in
elab "name_registry_entry25" entryName:ident : tactic => withMainContext do
  for decl in ← getLCtx do
    if decl.type.isAppOf ``Eq then
      let lhs := decl.type.getAppArgs[1]!
      if lhs.isAppOf ``core.array.equality.PartialEqArray.ne then
        for arg in lhs.getAppArgs do
          if arg.isAppOf ``aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV1.verifier_program then
            let es ← Term.exprToSyntax arg.getAppArgs.back!
            evalTactic (← `(tactic| let $entryName:ident := $es))
            return
  throwError "no checked registry entry"

theorem v1_branch_entry25 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1) (slot : U64) (authenticated : registry.AuthenticatedVerifierSelectionV1)
    (flag : (policy.flags &&& 2#u8) = 0#u8)
    (success : registry.authenticate_verifier_selection_v1 pool policy (Registry18 a) selection slot = .ok (.Ok authenticated)) :
    ∃ (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      entry.verifier_program = selection.verifier_program := by
  have registryLength : Slice.len (Registry18 a) = 2#usize := by
    apply UScalar.eq_of_val_eq; simp [Registry18,Slice.len_val]
  have registry0 : Slice.index_usize (Registry18 a) 0#usize = .ok (a 7) := by simp [Registry18,Slice.index_usize]
  have registry1 : Slice.index_usize (Registry18 a) 1#usize = .ok (a 8) := by simp [Registry18,Slice.index_usize]
  have immFlag : aspis_statement.pool_v1.format.POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT = .ok (2#u8) :=
    AspisRefine.PoolHash3.policy_deployment_flag3
  unfold registry.authenticate_verifier_selection_v1 at success
  simp only [flag,immFlag,registryLength,registry0,registry1,lift,bind_ok,
    show (0#u8 != 0#u8) = false from rfl, show (2#usize != 2#usize) = false from rfl,
    Bool.false_eq_true,ite_false] at success
  accepted_steps24 success
  all_goals
    name_registry_entry25 entry
    refine ⟨entry,_,_,_,by assumption,by assumption,?_,?_⟩
    · eapply mapped_source_ok10 <;> assumption
    · apply array_ne_false24
      first
      | assumption
      | (rw [‹core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 _ _ = Result.ok _›]
         congr 1; simpa using ‹¬ _ = true›)

theorem authenticated_registered25
    (resultOk : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1) (slot : U64) (authenticated : registry.AuthenticatedVerifierSelectionV1)
    (success : registry.authenticate_verifier_selection_v1 pool policy (Registry18 a) selection slot = .ok (.Ok authenticated)) :
    RegisteredProgram25 policy a selection.verifier_program := by
  have immFlag : aspis_statement.pool_v1.format.POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT = .ok (2#u8) :=
    AspisRefine.PoolHash3.policy_deployment_flag3
  by_cases flag : (policy.flags &&& 2#u8) = 0#u8
  · exact Or.inl ⟨flag,v1_branch_entry25 pool a policy selection slot authenticated flag success⟩
  · refine Or.inr ⟨flag,?_⟩
    have set : ((policy.flags &&& 2#u8) != 0#u8) = true := by simpa [bne_iff_ne] using flag
    unfold registry.authenticate_verifier_selection_v1 at success
    simp only [immFlag,lift,bind_ok,set,ite_true] at success
    accepted_steps24 success
    exact authenticate_v2_entry25 resultOk pool a policy selection slot authenticated (by assumption)

theorem dispatch_registered25
    (resultOk : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (slot : U64)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (success : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok dispatch)) :
    ∃ program : Array U8 32#usize, solana_pubkey.Pubkey.to_bytes dispatch.selected_verifier = .ok program ∧
      RegisteredProgram25 inputs.master.verifier_policy a program := by
  obtain ⟨selection,authenticated,checked,keyBytes⟩ := dispatch_authentication24 pool a inputs slot dispatch success
  exact ⟨selection.verifier_program,keyBytes,
    authenticated_registered25 resultOk (a 0).key a inputs.master.verifier_policy selection slot authenticated checked⟩

#print axioms authenticated_registered25
#print axioms dispatch_registered25
end AspisRefine.BorrowFix25
end
