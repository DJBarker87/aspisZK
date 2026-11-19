import AspisDepositCpiFrame17

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix17
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- A successful range check entails the non-wrapping numeric guards. -/
theorem range_fits17 (len start stop : Usize) (bytes : Slice U8)
    (fits : pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true) :
    start.val ≤ stop.val ∧ stop.val - start.val = bytes.val.length ∧ stop.val ≤ len.val := by
  unfold pair_forest.write_range_fits_v1 at fits
  split at fits
  · rename_i ordered
    simp only [lift,bind_ok] at fits
    split at fits
    · rename_i sized
      have eq := congrArg UScalar.val sized
      rw [AspisRefine.BorrowFix12.small_sub12 stop start ordered,Slice.len_val] at eq
      exact ⟨ordered,eq,by simpa using fits⟩
    · simp at fits
  · simp at fits

/-- Length read at the emitted helper is linked to this invocation's entry. -/
theorem entry_length17 (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (root : Execution21) (j : Fin 8) (index len : Usize)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells (EntrySlice10 a) root)
    (member : Slice.index_usize (EntrySlice10 a) index = .ok (a j))
    (read : pair_forest.account_data_len_v1 (a j) = .ok (.Ok len)) :
    len.val = (root.pre (a j).key).copied_data.deref.val.length := by
  unfold pair_forest.account_data_len_v1 at read
  accepted_steps read
  all_goals
    have same := carried (a j) _ _ _ (by assumption) (by assumption)
    have physical := entry _ _ member
    have equal := core.result.Result.Ok.inj (Result.ok_injective read)
    subst len
    rw [Slice.len_val,same,physical]

/-- Source write success supplies both old lengths and all three fit checks.
Both reads precede the first write in the emitted helper. -/
theorem source_write_bounds17 (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
    (append : history.RootPageAppendOneV1)
    (appended : history.root_page_append_one_v1 header inputs.append.root = .ok append)
    (success : pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) 2#usize none
      (.ExistingSamePage header) inputs = .ok (.Ok ())) :
    ∃ laneLen pageLen : Usize,
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 2) = .ok (.Ok pageLen) ∧
      (0#usize).val ≤ (768#usize).val ∧
      (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
      (768#usize).val ≤ laneLen.val ∧
      append.root_start.val ≤ append.root_end.val ∧
      append.root_end.val - append.root_start.val = (Array.to_slice append.root_bytes).val.length ∧
      append.root_end.val ≤ pageLen.val ∧
      append.filled_start.val ≤ append.filled_end.val ∧
      append.filled_end.val - append.filled_start.val = (Array.to_slice append.filled_bytes).val.length ∧
      append.filled_end.val ≤ pageLen.val := by
  have lane : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have page : Slice.index_usize (EntrySlice10 a) 2#usize = .ok (a 2) := by
    simp [EntrySlice10,Slice.index_usize]
  unfold pair_forest.write_deposit_accounts_v1 pair_forest.deposit_page_write_v1 at success
  simp only [lane,page,appended,bind_ok,uncurry_apply_pair,lift,AspisRefine.BorrowFix12.lane_size12,
    pair_forest.created_or_account_data_len_v1] at success
  accepted_steps success
  all_goals
    match goal with
    | hl : pair_forest.account_data_len_v1 (a 1) = .ok (.Ok ?laneLen),
      hp : pair_forest.account_data_len_v1 (a 2) = .ok (.Ok ?pageLen),
      lf : pair_forest.write_range_fits_v1 ?laneLen _ _ _ = .ok true,
      pf : pair_forest.root_page_write_fits_v1 _ ?pageLen = .ok true |- _ =>
      have rootFits := pf
      unfold pair_forest.root_page_write_fits_v1 at rootFits
      simp only [lift,bind_ok] at rootFits
      accepted_steps rootFits
      all_goals
        have laneFit := range_fits17 laneLen (0#usize) (768#usize) (Array.to_slice inputs.next_lane_image) lf
        have rootFit := range_fits17 pageLen append.root_start append.root_end (Array.to_slice append.root_bytes) (by assumption)
        have filledFit := range_fits17 pageLen append.filled_start append.filled_end (Array.to_slice append.filled_bytes) (by assumption)
        exact ⟨laneLen,pageLen,hl,hp,laneFit.1,laneFit.2.1,laneFit.2.2,
          rootFit.1,rootFit.2.1,rootFit.2.2,filledFit⟩

#print axioms range_fits17
#print axioms entry_length17
#print axioms source_write_bounds17
end AspisRefine.BorrowFix17
end
