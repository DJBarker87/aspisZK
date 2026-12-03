import AspisWithdrawUnique20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- The only additional primitive core observation reached by this layout. -/
def ObsThen20 : Prop := core.bool.Bool.then_some true (16#usize) = .ok (some (16#usize))

/-- Assemble the emitted SamePage layout from its validated current page.
The precursor page equation is discharged by page_boundary20 at the join. -/
theorem layout_from_page20 (fixed : Fixed10) (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (lane : Lane12)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (header : history.RootPageHeaderV1)
    (unique : Function.Injective (fun i => (a i).key))
    (indexOne : lane.tree.next_leaf_index = 1#u64) (nextZero : hints.next_page = 0#u8)
    (thenSome : ObsThen20)
    (page : pair_forest.validate_lane_current_page pool (a 2) (a 3) lane true (some hints.current_page) =
      .ok (.Ok header)) :
    pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) lane true false false hints =
      .ok (.Ok (Layout18 header)) := by
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have at3 : Slice.index_usize (Entry18 a) 3#usize = .ok (a 3) := by simp [Entry18,Slice.index_usize]
  have width : Slice.len (Entry18 a) = 18#usize := by apply UScalar.eq_of_val_eq; simp [Entry18,Slice.len]
  have oneTwo : U64.wrapping_add (1#u64) (1#u64) = 2#u64 := by decide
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
  have w16_0 : Usize.wrapping_add (16#usize) (0#usize) = 16#usize :=
    usize_add_eq _ _ _ (by decide)
  have w17_1 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize :=
    usize_add_eq _ _ _ (by decide)
  have w5_0 : Usize.wrapping_add (5#usize) (0#usize) = 5#usize :=
    usize_add_eq _ _ _ (by decide)
  have checked : Usize.checked_add (11#usize) (5#usize) = some (16#usize) :=
    checked_add_small2 _ _ _ (by decide)
  have uniqueOk := unique_seventeen20 a unique fixed.1 fixed.2.1
  have exactCount : pair_forest.require_exact_account_count (Entry18 a) (18#usize) = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,width]
  change core.bool.Bool.then_some true (16#usize) = .ok (some (16#usize)) at thenSome
  unfold pair_forest.plan_pair_forest_spend_layout_v1
  simp only [pair_capacity_value3,indexOne,width,at2,at3,oneTwo,locations_one_two19.1,locations_one_two19.2,
    lift,bind_ok]
  norm_num only [ge_iff_le,UScalar.le_equiv,UScalar.ofNatCore_val_eq,Nat.reduceLT,ite_false,ite_true]
  simp [page,nextZero,w4_1,w4_2,w4_3,w4_5,w4_6,w4_7,w5_0,w16_1,w16_0,w17_1,checked,thenSome,
    pair_forest.spend_layout_custody_count_v1,
    core.option.Option.is_some,core.convert.num.FromUsizeBool.from,
    exactCount,uniqueOk,Layout18,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms layout_from_page20
end AspisRefine.BorrowFix20
end
