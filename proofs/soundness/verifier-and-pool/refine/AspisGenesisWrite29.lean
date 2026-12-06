import AspisGenesisStages29

/-! Round 29. The genesis write stage inverted: from success of the emitted
`write_deposit_accounts_v1` on the program-owned zeroed page, the prefix
computation, the two length reads, the two numeric fit guards and the two
primitive write successes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix29
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix26 AspisRefine.BorrowFix28 AspisRefine.BorrowFix17
attribute [local instance] Classical.propDecidable

theorem write_genesis_inv29
    (a : Nat → solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1) (bump : U8)
    (success : pair_forest.write_deposit_accounts_v1 (Entry28 a) 2#usize none
      (.FreshGenesis .ProgramOwnedZeroed bump) inputs = .ok (.Ok ())) :
    ∃ (prefixBytes : Array U8 128#usize) (laneLen pageLen : Usize),
      history.new_root_page_prefix_two_v1 (a 1).key 0#u64 0#u64 inputs.lane.tree.root
        inputs.append.root = .ok prefixBytes ∧
      pair_forest.account_data_len_v1 (a 1) = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 (a 2) = .ok (.Ok pageLen) ∧
      ((0#usize).val ≤ (768#usize).val ∧
        (768#usize).val - (0#usize).val = (Array.to_slice inputs.next_lane_image).val.length ∧
        (768#usize).val ≤ laneLen.val) ∧
      ((0#usize).val ≤ (128#usize).val ∧
        (128#usize).val - (0#usize).val = (Array.to_slice prefixBytes).val.length ∧
        (128#usize).val ≤ pageLen.val) ∧
      account_write.write_account_data_v1 (a 1) 0#usize 768#usize
        (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 (a 2) 0#usize 128#usize
        (Array.to_slice prefixBytes) = .ok (.Ok ()) := by
  have lane : Slice.index_usize (Entry28 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [Entry28,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have page : Slice.index_usize (Entry28 a) 2#usize = .ok (a 2) := by
    simp [Entry28,Slice.index_usize]
  unfold pair_forest.write_deposit_accounts_v1 pair_forest.deposit_page_write_v1 at success
  simp only [lane,page,bind_ok,uncurry_apply_pair,lift,AspisRefine.BorrowFix12.lane_size12,
    pair_forest.created_or_account_data_len_v1] at success
  accepted_steps success
  rename_i s6 triple hdep s5 pg hpg s4 laneLen hl s3 pageLen hp s2 hlf s1 hrf s0 u hw
  obtain ⟨prefixBytes,hprefix,htriple⟩ := bind_ok_inv _ _ _ hdep
  have tripleEq := Result.ok_injective htriple
  subst tripleEq
  have pgEq : pg = a 2 := Result.ok_injective (hpg.symm.trans page)
  subst pgEq
  have laneFit := range_fits17 laneLen (0#usize) (768#usize) (Array.to_slice inputs.next_lane_image) hlf
  unfold pair_forest.root_page_write_fits_v1 at hrf
  simp only [lift,bind_ok,AspisRefine.PoolHash27.prefix128_27] at hrf
  have pageFit := range_fits17 pageLen (0#usize) (128#usize) (Array.to_slice prefixBytes) hrf
  unfold pair_forest.write_root_page_v1 at success
  simp only [lift,bind_ok,AspisRefine.PoolHash27.prefix128_27] at success
  exact ⟨prefixBytes,laneLen,pageLen,hprefix,hl,hp,laneFit,pageFit,hw,success⟩

#print axioms write_genesis_inv29

end AspisRefine.BorrowFix29
end
