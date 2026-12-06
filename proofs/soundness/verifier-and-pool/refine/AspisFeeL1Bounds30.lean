import AspisFeeL1Fields30
import AspisWithdrawWriteBounds24
import AspisWithdrawObservations24


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.FeeL1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
def FourWrites19 (a : Fin 19 → solana_account_info.AccountInfo)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1) : Prop :=
  account_write.write_account_data_v1 (a 2) 0#usize 768#usize (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 3) append.root_start append.root_end (Array.to_slice append.root_bytes) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 3) append.filled_start append.filled_end (Array.to_slice append.filled_bytes) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 4) 0#usize 208#usize (Array.to_slice marker.encoded_marker) = .ok (.Ok ())

theorem source_write_bounds19 (a : Fin 19 → solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (verified : pair_forest.TerminalVerifiedV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (append : history.RootPageAppendOneV1)
    (appended : history.root_page_append_one_v1 header verified.authenticated.value.verified_afterstate.next_root = .ok append)
    (success : pair_forest.write_terminal_accounts_v1 (Entry19 a) (Layout19 header) inputs.lane verified marker.encoded_marker none = .ok (.Ok ())) :
    ∃ laneLen pageLen markerLen,
      pair_forest.account_data_len_v1 (a 2) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 3) = .ok (.Ok pageLen) ∧
      pair_forest.account_data_len_v1 (a 4) = .ok (.Ok markerLen) ∧
      NumericBounds24 laneLen 0#usize 768#usize (Array.to_slice verified.next_lane_image) ∧
      NumericBounds24 pageLen append.root_start append.root_end (Array.to_slice append.root_bytes) ∧
      NumericBounds24 pageLen append.filled_start append.filled_end (Array.to_slice append.filled_bytes) ∧
      NumericBounds24 markerLen 0#usize 208#usize (Array.to_slice marker.encoded_marker) ∧
      FourWrites19 a verified marker append := by
  have at2 : Slice.index_usize (Entry19 a) 2#usize = .ok (a 2) := by simp [Entry19,Slice.index_usize]
  have at3 : Slice.index_usize (Entry19 a) 3#usize = .ok (a 3) := by simp [Entry19,Slice.index_usize]
  have at4 : Slice.index_usize (Entry19 a) 4#usize = .ok (a 4) := by simp [Entry19,Slice.index_usize]
  unfold pair_forest.write_terminal_accounts_v1 pair_forest.terminal_page_write_v1 at success
  simp only [Layout19,at2,at3,at4,appended,bind_ok,lift,uncurry_apply_pair,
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

theorem entry_length19 (a : Fin 19 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (root : Execution21) (j : Fin 19) (len : Usize)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells (Entry19 a) root)
    (read : pair_forest.account_data_len_v1 (a j) = .ok (.Ok len)) :
    len.val = (root.pre (a j).key).copied_data.deref.val.length := by
  unfold pair_forest.account_data_len_v1 at read
  accepted_steps24 read
  all_goals
    have same := carried (a j) _ _ _ (by source_fact24) (by source_fact24)
    have physical := entry (Usize.ofNat j.val (by have := j.isLt; scalar_tac)) (a j)
      (by fin_cases j <;> simp [Entry19,Slice.index_usize])
    have equal := core.result.Result.Ok.inj (Result.ok_injective read)
    subst len
    rw [Slice.len_val,same,physical]


variable (pool : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
  (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
  (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
  (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
  (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan fplan : vault.LegacyWithdrawalTransferPlanV1)
  (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
  (append : history.RootPageAppendOneV1)

theorem invoke_at_source19
    (source : SourceSites19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append) :
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
      pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
      dispatch (a 10) (a 0) (a 1) (a 2) (Registry18 (V19 a)) (a 9) (VerifierCheckpoint18 (V19 a)) () =
        .ok (.Ok verified.authenticated,()) := by
  obtain ⟨other,planned,invoked⟩ := verify_dispatch24F pool a inputs header slot verified source.2.2.2.2.1
  have same := core.result.Result.Ok.inj (Result.ok_injective (planned.symm.trans source.2.2.2.1))
  subst other
  exact invoked

theorem writes_at_source19
    (source : SourceSites19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append)
    (handler : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry19 a) data slot rent runtime = .ok (.Ok (),runtimeOut)) :
    pair_forest.write_terminal_accounts_v1 (Entry19 a) (Layout19 header) inputs.lane verified marker.encoded_marker none = .ok (.Ok ()) := by
  obtain ⟨otherInputs,layout,otherMarker,withdrawal,feePlan,created,runtime1,runtime2,otherVerified,loaded,prepared,verifiedOk,settled,feeSettled,writes⟩ :=
    handler_stages27 pool a data slot rent runtime runtimeOut handler
  have inputsEq := core.result.Result.Ok.inj (Result.ok_injective (loaded.symm.trans source.1))
  subst otherInputs
  have prepEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (prepared.symm.trans source.2.1)))
  have layoutEq := congrArg Prod.fst prepEq
  have markerEq := congrArg (fun x => x.2.1) prepEq
  have createdEq := congrArg (fun x => x.2.2.2.2) prepEq
  dsimp only at layoutEq markerEq createdEq
  rw [layoutEq] at verifiedOk writes
  rw [markerEq,createdEq] at writes
  have verifiedEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (verifiedOk.symm.trans source.2.2.2.2.1)))
  try dsimp only at verifiedEq
  rw [verifiedEq] at writes
  exact writes

theorem source_plan_unique19
    {otherInputs : pair_forest.TerminalInputsV1} {otherHeader : history.RootPageHeaderV1}
    {otherMarker : nullifier.PlannedPairForestNullifierMarkerV1} {otherPlan otherFplan : vault.LegacyWithdrawalTransferPlanV1}
    {otherVerified : pair_forest.TerminalVerifiedV1} {otherDispatch : pair_forest_dispatch.PlannedPairForestDispatchV1}
    {otherAppend : history.RootPageAppendOneV1}
    (left : SourceSites19 pool a data slot rent runtime runtimeOut inputs header marker plan fplan verified dispatch append)
    (right : SourceSites19 pool a data slot rent runtime runtimeOut otherInputs otherHeader otherMarker otherPlan otherFplan otherVerified otherDispatch otherAppend) :
    inputs = otherInputs ∧ plan = otherPlan ∧ fplan = otherFplan := by
  have inputsEq := core.result.Result.Ok.inj (Result.ok_injective (left.1.symm.trans right.1))
  subst otherInputs
  have prepEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (left.2.1.symm.trans right.2.1)))
  have planEq := congrArg (fun x => x.2.2.1) prepEq
  have feeEq := congrArg (fun x => x.2.2.2.1) prepEq
  dsimp only at planEq feeEq
  exact ⟨rfl,pair_forest.TerminalWithdrawalPlanV1.Spl.inj (Option.some.inj planEq),
    pair_forest.TerminalWithdrawalPlanV1.Spl.inj (Option.some.inj feeEq)⟩

#print axioms source_write_bounds19
#print axioms entry_length19
#print axioms invoke_at_source19
#print axioms writes_at_source19
#print axioms source_plan_unique19

end AspisRefine.FeeL1
end
