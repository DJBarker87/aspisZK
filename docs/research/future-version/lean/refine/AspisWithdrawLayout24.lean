import AspisWithdrawEntryCounter24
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

theorem layout_same_page24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (lane : Lane12) (withdrawal hasFee is_native : Bool)
    (flag : withdrawal = true)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (n : Nat) (counter : lane.tree.next_leaf_index.val = n)
    (positive : 0 < n) (bounded : n+1 < 2^64) (samePage : n/256 = (n+1)/256)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (success : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) lane withdrawal hasFee is_native hints = .ok (.Ok layout)) :
    ∃ header, layout = Layout18 header ∧ hasFee = false ∧ is_native = false ∧
      pair_forest.validate_lane_current_page pool (a 2) (a 3) lane true (some hints.current_page) = .ok (.Ok header) := by
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have at3 : Slice.index_usize (Entry18 a) 3#usize = .ok (a 3) := by simp [Entry18,Slice.index_usize]
  have width : Slice.len (Entry18 a) = 18#usize := by apply UScalar.eq_of_val_eq; simp [Entry18,Slice.len]
  have nonzero : lane.tree.next_leaf_index ≠ 0#u64 := by intro e; have bad := congrArg UScalar.val e; simp only [counter,UScalar.ofNatCore_val_eq] at bad; omega
  have nextValue : (U64.wrapping_add lane.tree.next_leaf_index (1#u64)).val = n+1 := by
    rw [U64.wrapping_add_val_eq,counter]
    simp only [UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def] using bounded)
  obtain ⟨current,currentOk,currentPage,_⟩ := AspisRefine.PoolHash2.root_location_success lane.tree.next_leaf_index
  obtain ⟨next,nextOk,nextPage,_⟩ := AspisRefine.PoolHash2.root_location_success (U64.wrapping_add lane.tree.next_leaf_index (1#u64))
  have pageEq : current.page_number = next.page_number := by
    apply UScalar.eq_of_val_eq
    rw [currentPage,nextPage,counter,nextValue,samePage]
  have w4_1 : Usize.wrapping_add (4#usize) (1#usize) = 5#usize := usize_add_eq _ _ _ (by decide)
  have w4_2 : Usize.wrapping_add (4#usize) (2#usize) = 6#usize := usize_add_eq _ _ _ (by decide)
  have w4_3 : Usize.wrapping_add (4#usize) (3#usize) = 7#usize := usize_add_eq _ _ _ (by decide)
  have w4_5 : Usize.wrapping_add (4#usize) (5#usize) = 9#usize := usize_add_eq _ _ _ (by decide)
  have w4_6 : Usize.wrapping_add (4#usize) (6#usize) = 10#usize := usize_add_eq _ _ _ (by decide)
  have w4_7 : Usize.wrapping_add (4#usize) (7#usize) = 11#usize := usize_add_eq _ _ _ (by decide)
  have w16_1 : Usize.wrapping_add (16#usize) (1#usize) = 17#usize := usize_add_eq _ _ _ (by decide)
  have w11_1 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize := usize_add_eq _ _ _ (by decide)
  have w5_0 : Usize.wrapping_add (5#usize) (0#usize) = 5#usize := usize_add_eq _ _ _ (by decide)
  have w5_1 : Usize.wrapping_add (5#usize) (1#usize) = 6#usize := usize_add_eq _ _ _ (by decide)
  have w2_0 : Usize.wrapping_add (2#usize) (0#usize) = 2#usize := usize_add_eq _ _ _ (by decide)
  have w2_1 : Usize.wrapping_add (2#usize) (1#usize) = 3#usize := usize_add_eq _ _ _ (by decide)
  have checkedTrue : Usize.checked_add (11#usize) (5#usize) = some (16#usize) := AspisRefine.PoolHash2.checked_add_small2 _ _ _ (by decide)
  have checkedSix : Usize.checked_add (11#usize) (6#usize) = some (17#usize) := AspisRefine.PoolHash2.checked_add_small2 _ _ _ (by decide)
  have checkedTwo : Usize.checked_add (11#usize) (2#usize) = some (13#usize) := AspisRefine.PoolHash2.checked_add_small2 _ _ _ (by decide)
  have checkedThree : Usize.checked_add (11#usize) (3#usize) = some (14#usize) := AspisRefine.PoolHash2.checked_add_small2 _ _ _ (by decide)
  have checkedFalse : Usize.checked_add (11#usize) (0#usize) = some (11#usize) := AspisRefine.PoolHash2.checked_add_small2 _ _ _ (by decide)
  unfold AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24 at thenRow
  have w13_1 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize := usize_add_eq _ _ _ (by decide)
  have w14_1 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize := usize_add_eq _ _ _ (by decide)
  have w15_1 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have w16_0 : Usize.wrapping_add (16#usize) (0#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have w17_1 : Usize.wrapping_add (17#usize) (1#usize) = 18#usize := usize_add_eq _ _ _ (by decide)
  have w18_1 : Usize.wrapping_add (18#usize) (1#usize) = 19#usize := usize_add_eq _ _ _ (by decide)
  have count15 : pair_forest.require_exact_account_count (Entry18 a) (15#usize) = .ok (.Err solana_program_error.ProgramError.InvalidArgument) := by
    simp [pair_forest.require_exact_account_count,width]
  have count16 : pair_forest.require_exact_account_count (Entry18 a) (16#usize) = .ok (.Err solana_program_error.ProgramError.InvalidArgument) := by
    simp [pair_forest.require_exact_account_count,width]
  have count19 : pair_forest.require_exact_account_count (Entry18 a) (19#usize) = .ok (.Err solana_program_error.ProgramError.NotEnoughAccountKeys) := by
    simp [pair_forest.require_exact_account_count,width]
  have count12 : pair_forest.require_exact_account_count (Entry18 a) (12#usize) = .ok (.Err solana_program_error.ProgramError.InvalidArgument) := by
    simp [pair_forest.require_exact_account_count,width]
  have count17 : pair_forest.require_exact_account_count (Entry18 a) (18#usize) = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,width]
  subst flag
  cases is_native <;> cases hasFee <;> unfold pair_forest.plan_pair_forest_spend_layout_v1 pair_forest.spend_layout_custody_count_v1 at success
  all_goals
    simp only [width,at2,at3,currentOk,nextOk,lift,bind_ok,ite_eq_right nonzero,ite_eq_left pageEq,
      Bool.false_eq_true,ite_false,ite_true,w4_1,w4_2,w4_3,w4_5,w4_6,w4_7,w5_0,w5_1,w2_0,w2_1,
      checkedTrue,checkedSix,checkedTwo,checkedThree,checkedFalse,thenRow,core.option.Option.is_some,Option.isSome,core.convert.num.FromUsizeBool.from,
      w13_1,w14_1,w15_1,w16_1,w16_0,w17_1,w18_1,w11_1,count12,count15,count16,count17,count19,core.result.Result.Insts.CoreOpsTry.branch] at success
    accepted_steps success
    all_goals
      have same := core.result.Result.Ok.inj (Result.ok_injective success)
      refine ⟨_,same.symm,rfl,rfl,?_⟩
      have hv0 := ‹pair_forest.validate_lane_current_page pool (a 2) (a 3) lane true (some hints.current_page) = Result.ok _›
      rw [hv0]
      generalize ‹core.result.Result history.RootPageHeaderV1 solana_program_error.ProgramError› = y at *
      cases y with
      | Err e => simp at *
      | Ok v => simp_all

#print axioms layout_same_page24
end AspisRefine.BorrowFix24
end
