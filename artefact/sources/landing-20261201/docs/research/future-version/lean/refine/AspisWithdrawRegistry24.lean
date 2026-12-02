import AspisWithdrawObservations24
import AspisPoolHashPolicy3
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Candidate caller configuration: this invocation loads the legacy policy
mode, whose flags are zero. No registry entry, callee or return value occurs
in this premise. -/
def LegacyRegistryMode24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8) : Prop :=
  ∀ inputs, pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs) →
    inputs.master.verifier_policy.flags = 0#u8

theorem array_ne_false24 {n : Usize} (a b : Array U8 n)
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false) : a = b := by
  change (do let eq ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
             Result.ok (!eq)) = .ok false at h
  obtain ⟨eq,he,h⟩ := bind_ok_inv _ _ _ h
  have ht : eq = true := by cases eq <;> simp_all
  subst eq
  have he' : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 (Array.to_slice a) (Array.to_slice b) = .ok true := by
    simpa [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice] using he
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 (Array.to_slice a) (Array.to_slice b)
    (by intro x y; simp)
  rw [he'] at hs
  have hab : Array.to_slice a = Array.to_slice b := by simpa using hs
  apply Aeneas.Std.Array.ext
  simpa [Array.to_slice] using congrArg Slice.val hab

open Lean Meta Elab Tactic in
elab "name_registry_entry24" entryName:ident : tactic => withMainContext do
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

theorem legacy_registry_entry24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1) (slot : U64) (authenticated : registry.AuthenticatedVerifierSelectionV1)
    (flag : policy.flags = 0#u8)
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
  have immFlag : aspis_statement.pool_v1.format.POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_DEPLOYMENT = .ok (2#u8) := AspisRefine.PoolHash3.policy_deployment_flag3
  have zeroAnd : ((0#u8) &&& (2#u8)) = 0#u8 := by decide
  unfold registry.authenticate_verifier_selection_v1 at success
  simp only [flag,immFlag,zeroAnd,registryLength,registry0,registry1,lift,bind_ok,
    show (0#u8 != 0#u8) = false from rfl, show (2#usize != 2#usize) = false from rfl,
    Bool.false_eq_true,ite_false] at success
  accepted_steps24 success
  all_goals
    name_registry_entry24 entry
    refine ⟨entry,_,_,_,by assumption,by assumption,?_,?_⟩
    · eapply mapped_source_ok10 <;> assumption
    · apply array_ne_false24
      first
      | assumption
      | (rw [‹core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 _ _ = Result.ok _›]
         congr 1; simpa using ‹¬ _ = true›)

theorem dispatch_authentication24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1) (slot : U64)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (success : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 pool (a 0) (a 1) (a 2)
      inputs.master.verifier_policy (Registry18 a) (a 9) (a 10) (VerifierCheckpoint18 a) inputs.request slot = .ok (.Ok dispatch)) :
    ∃ (selection : registry.VerifierSelectionV1) (authenticated : registry.AuthenticatedVerifierSelectionV1),
      registry.authenticate_verifier_selection_v1 (a 0).key inputs.master.verifier_policy (Registry18 a) selection slot = .ok (.Ok authenticated) ∧
      solana_pubkey.Pubkey.to_bytes dispatch.selected_verifier = .ok selection.verifier_program := by
  unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1 at success
  accepted_steps24 success
  all_goals
    unfold pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1 at success
    accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    exact ⟨_,_,by assumption,by assumption⟩

#print axioms dispatch_authentication24

#print axioms array_ne_false24
#print axioms legacy_registry_entry24
end AspisRefine.BorrowFix24
end
