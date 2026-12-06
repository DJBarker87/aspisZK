import AspisRolloverOwnedPrepare34
import AspisRolloverWrite30
import AspisGenesisWrite28

/-! Round 34. The emitted `write_deposit_accounts_v1` for the rollover mode with the
program-owned next page: the lane length comes from the lane borrow, the page length
from the borrow of the next page itself (no created copy; the mode carries `none`),
both fit checks pass (768 against 768, 96 against 8256), and the two writes are the two
primitive write observations. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix34
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash3 AspisRefine.BorrowFix28 AspisRefine.BorrowFix30
attribute [local instance] Classical.propDecidable

theorem write_rollover34
    (a : Nat → solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1) (bump : U8)
    (prefixBytes : Array U8 96#usize)
    (laneGuard pageGuard : core.cell.Ref (Slice U8))
    (laneRelease pageRelease :
      core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (laneImage : Array U8 768#usize)
    (sequenceEq : inputs.append.root_sequence = 256#u64)
    (laneBorrow : solana_account_info.AccountInfo.try_borrow_data (a 1) = .ok (.Ok laneGuard,laneRelease))
    (laneRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref laneGuard = .ok (Array.to_slice laneImage))
    (pageBorrow : solana_account_info.AccountInfo.try_borrow_data (a 3) = .ok (.Ok pageGuard,pageRelease))
    (pageRead : core.cell.Ref.Insts.CoreOpsDerefDeref.deref pageGuard =
      .ok (Array.to_slice (zeroBytes3 8256#usize)))
    (prefixOk : history.new_root_page_prefix_one_v1 (a 1).key 1#u64 256#u64 inputs.append.root = .ok prefixBytes)
    (writeLane : account_write.write_account_data_v1 (a 1) 0#usize 768#usize
      (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()))
    (writePage : account_write.write_account_data_v1 (a 3) 0#usize 96#usize
      (Array.to_slice prefixBytes) = .ok (.Ok ())) :
    pair_forest.write_deposit_accounts_v1 (Entry30 a) 3#usize none
      (.FreshRollover .ProgramOwnedZeroed 1#u64 bump) inputs = .ok (.Ok ()) := by
  have laneLen := length_from_borrow12 (a 1) laneGuard laneRelease _ laneBorrow laneRead
  have pageLen := length_from_borrow12 (a 3) pageGuard pageRelease _ pageBorrow pageRead
  simp only [array_len12] at laneLen pageLen
  have sub768 : Usize.wrapping_sub (768#usize) (0#usize) = 768#usize := by
    apply UScalar.eq_of_val_eq
    simpa using small_sub12 (768#usize) (0#usize) (by decide)
  have sub96 : Usize.wrapping_sub (96#usize) (0#usize) = 96#usize := by
    apply UScalar.eq_of_val_eq
    simpa using small_sub12 (96#usize) (0#usize) (by decide)
  simp [pair_forest.write_deposit_accounts_v1,Entry30,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX,
    pair_forest.deposit_page_write_v1,sequenceEq,prefixOk,laneLen,pageLen,pair_forest.created_or_account_data_len_v1,
    pair_forest.write_range_fits_v1,pair_forest.root_page_write_fits_v1,
    pair_forest.write_root_page_v1,writeLane,writePage,
    lane_size12,array_len12,sub768,sub96,AspisRefine.PoolHash27.prefix96_27,lift,bind_tc_eq]

#print axioms write_rollover34
end AspisRefine.BorrowFix34
end
