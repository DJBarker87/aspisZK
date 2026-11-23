import AspisWithdrawLayout20
import AspisWithdrawNextBoundary19

/-! Round 47, part 2b. The spend-layout planning of the withdrawal for a lane whose next leaf index is 2 (the state after
one deposit): `layout_from_page47` is `layout_from_page20` (AspisWithdrawLayout20.lean:18) with the lane index 2 in place of 1;
`locations_two_three47` is `locations_one_two19` (AspisWithdrawNextBoundary19.lean:34) for leaves 2 and 3. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix47
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Pure locations of leaves 2 and 3, through the existing POOL-HASH theorem `root_location_success`. -/
theorem locations_two_three47 :
    aspis_statement.pool_v1.root_history.root_history_location (2#u64) = .ok ⟨0#u64,2#u16⟩ ∧
    aspis_statement.pool_v1.root_history.root_history_location (3#u64) = .ok ⟨0#u64,3#u16⟩ := by
  constructor
  · obtain ⟨loc,observed,page,slot⟩ := root_location_success (2#u64)
    have hp : loc.page_number = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using page
    have hs : loc.slot = 2#u16 := by apply UScalar.eq_of_val_eq; simpa using slot
    have same : loc = ⟨0#u64,2#u16⟩ := by cases loc; simp_all
    simpa only [same] using observed
  · obtain ⟨loc,observed,page,slot⟩ := root_location_success (3#u64)
    have hp : loc.page_number = 0#u64 := by apply UScalar.eq_of_val_eq; simpa using page
    have hs : loc.slot = 3#u16 := by apply UScalar.eq_of_val_eq; simpa using slot
    have same : loc = ⟨0#u64,3#u16⟩ := by cases loc; simp_all
    simpa only [same] using observed

theorem layout_from_page47 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (lane : Lane12)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (header : history.RootPageHeaderV1)
    (unique : Function.Injective (fun i => (a i).key))
    (indexTwo : lane.tree.next_leaf_index = 2#u64) (nextZero : hints.next_page = 0#u8)
    (thenSome : ObsThen20)
    (page : pair_forest.validate_lane_current_page pool (a 2) (a 3) lane true (some hints.current_page) =
      .ok (.Ok header)) :
    pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) lane true hints =
      .ok (.Ok (Layout18 header)) := by
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have at3 : Slice.index_usize (Entry18 a) 3#usize = .ok (a 3) := by simp [Entry18,Slice.index_usize]
  have width : Slice.len (Entry18 a) = 17#usize := by apply UScalar.eq_of_val_eq; simp [Entry18,Slice.len]
  have twoThree : U64.wrapping_add (2#u64) (1#u64) = 3#u64 := by decide
  have w4_1 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4_2 : Usize.wrapping_add (4#usize) (2#usize) = 6#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4_3 : Usize.wrapping_add (4#usize) (3#usize) = 7#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4_5 : Usize.wrapping_add (4#usize) (5#usize) = 9#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4_6 : Usize.wrapping_add (4#usize) (6#usize) = 10#usize :=
    usize_add_eq _ _ _ (by decide)
  have w4_7 : Usize.wrapping_add (4#usize) (7#usize) = 11#usize :=
    usize_add_eq _ _ _ (by decide)
  have w16_1 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize :=
    usize_add_eq _ _ _ (by decide)
  have checked : Usize.checked_add (11#usize) (5#usize) = some (16#usize) :=
    checked_add_small2 _ _ _ (by decide)
  have uniqueOk := unique_seventeen20 a unique fixed.1 fixed.2.1
  have exactCount : pair_forest.require_exact_account_count (Entry18 a) (17#usize) = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,width]
  change core.bool.Bool.then_some true (16#usize) = .ok (some (16#usize)) at thenSome
  unfold pair_forest.plan_pair_forest_spend_layout_v1
  simp only [pair_capacity_value3,indexTwo,width,at2,at3,twoThree,locations_two_three47.1,locations_two_three47.2,
    lift,bind_ok]
  norm_num only [ge_iff_le,UScalar.le_equiv,UScalar.ofNatCore_val_eq,Nat.reduceLT,ite_false,ite_true]
  simp [page,nextZero,w4_1,w4_2,w4_3,w4_5,w4_6,w4_7,w16_1,checked,thenSome,
    core.option.Option.is_some,core.convert.num.FromUsizeBool.from,
    exactCount,uniqueOk,Layout18,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms locations_two_three47
#print axioms layout_from_page47
end AspisRefine.BorrowFix47
end
