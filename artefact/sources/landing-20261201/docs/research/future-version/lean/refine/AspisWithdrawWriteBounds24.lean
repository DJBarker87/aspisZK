import AspisWithdrawSource24
import AspisDepositSourceBounds17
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
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

def NumericBounds24 (len start stop : Usize) (bytes : Slice U8) : Prop :=
  start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧ stop.val ≤ len.val

def FourWrites24 (a : Fin 18 → solana_account_info.AccountInfo)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1) : Prop :=
  account_write.write_account_data_v1 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) = .ok (.Ok ())

open Lean Meta Elab Tactic in
elab "source_fact24" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  unless target.isAppOf ``Eq do throwError "not equality"
  let head := target.getAppArgs[1]!.getAppFn
  for decl in ← getLCtx do
    if decl.type.isAppOf ``Eq && decl.type.getAppArgs[1]!.getAppFn == head then
      let fits ← withoutModifyingState <| withReducible <| isDefEq target decl.type
      if fits then
        unless ← withReducible (isDefEq target decl.type) do throwError "changed unification"
        (← getMainGoal).assign decl.toExpr
        replaceMainGoal []
        return
  throwError "no matching source fact"

theorem source_write_bounds24 (a : Fin 18 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1)
    (appended : history.root_page_append_one_v1 header verified.authenticated.value.verified_afterstate.next_root = .ok append)
    (success : pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 header) inputs.lane verified marker.encoded_marker none = .ok (.Ok ())) :
    ∃ laneLen pageLen markerLen,
      pair_forest.account_data_len_v1 (a 2) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 3) = .ok (.Ok pageLen) ∧
      pair_forest.account_data_len_v1 (a 4) = .ok (.Ok markerLen) ∧
      NumericBounds24 laneLen 0#usize 768#usize (Array.to_slice verified.next_lane_image) ∧
      NumericBounds24 pageLen append.root_start append.root_end (Array.to_slice append.root_bytes) ∧
      NumericBounds24 pageLen append.filled_start append.filled_end (Array.to_slice append.filled_bytes) ∧
      NumericBounds24 markerLen 0#usize 208#usize (Array.to_slice marker.encoded_marker) ∧
      FourWrites24 a verified marker append := by
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have at3 : Slice.index_usize (Entry18 a) 3#usize = .ok (a 3) := by simp [Entry18,Slice.index_usize]
  have at4 : Slice.index_usize (Entry18 a) 4#usize = .ok (a 4) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.write_terminal_accounts_v1 pair_forest.terminal_page_write_v1 at success
  simp only [Layout18,at2,at3,at4,appended,bind_ok,lift,uncurry_apply_pair,
    pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,
    pair_forest.created_or_account_data_len_v1,AspisRefine.BorrowFix12.lane_size12,
    aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES] at success
  unfold pair_forest.write_root_page_v1 at success
  accepted_steps24 success
  all_goals
    try casesm* Unit
    try simp only [Bool.not_eq_true] at *
    subst_vars
    have observations : ∃ laneLen pageLen markerLen,
      pair_forest.account_data_len_v1 (a 2) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 3) = .ok (.Ok pageLen) ∧
      pair_forest.account_data_len_v1 (a 4) = .ok (.Ok markerLen) ∧
      pair_forest.write_range_fits_v1 laneLen 0#usize 768#usize (Slice.len (Array.to_slice verified.next_lane_image)) = .ok true ∧
      pair_forest.write_range_fits_v1 markerLen 0#usize 208#usize (Slice.len (Array.to_slice marker.encoded_marker)) = .ok true ∧
      pair_forest.root_page_write_fits_v1 (.AppendOne append) pageLen = .ok true :=
      ⟨_,_,_,by source_fact24,by source_fact24,by source_fact24,by source_fact24,by source_fact24,by source_fact24⟩
    obtain ⟨laneLen,pageLen,markerLen,laneRead,pageRead,markerRead,laneFits,markerFits,rootFits⟩ := observations
    unfold pair_forest.root_page_write_fits_v1 at rootFits
    simp only [lift,bind_ok] at rootFits
    accepted_steps24 rootFits
    all_goals
      try simp only [Bool.not_eq_true] at *
      subst_vars
      refine ⟨laneLen,pageLen,markerLen,laneRead,pageRead,markerRead,
        AspisRefine.BorrowFix17.range_fits17 _ _ _ _ laneFits,
        AspisRefine.BorrowFix17.range_fits17 _ _ _ _ (by source_fact24),
        AspisRefine.BorrowFix17.range_fits17 _ _ _ _ (by source_fact24),
        AspisRefine.BorrowFix17.range_fits17 _ _ _ _ markerFits,?_⟩
      exact ⟨by source_fact24,by source_fact24,by source_fact24,by source_fact24⟩

theorem entry_length24 (a : Fin 18 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (root : Execution21) (j : Fin 18) (len : Usize)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells (Entry18 a) root)
    (read : pair_forest.account_data_len_v1 (a j) = .ok (.Ok len)) :
    len.val = (root.pre (a j).key).copied_data.deref.val.length := by
  unfold pair_forest.account_data_len_v1 at read
  accepted_steps24 read
  all_goals
    have same := carried (a j) _ _ _ (by source_fact24) (by source_fact24)
    have physical := entry (Usize.ofNat j.val (by have := j.isLt; scalar_tac)) (a j)
      (by fin_cases j <;> simp [Entry18,Slice.index_usize])
    have equal := core.result.Result.Ok.inj (Result.ok_injective read)
    subst len
    rw [Slice.len_val,same,physical]

#print axioms source_write_bounds24
#print axioms entry_length24
end AspisRefine.BorrowFix24
end
