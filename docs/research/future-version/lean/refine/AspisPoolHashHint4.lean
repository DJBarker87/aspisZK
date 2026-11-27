import AspisWithdrawComputationGoals18
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix18

theorem hint_split4 : HintSplitGoal18 := by
  intro request hints
  let wire : Slice U8 := Slice.from
    (request.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account]) (by simp; scalar_tac)
  refine ⟨wire,by simp [wire],?_⟩
  have len : Slice.len wire = 324#usize := by
    apply UScalar.eq_of_val_eq
    simp [wire,Slice.len,Slice.length]
  have sub : Usize.checked_sub 324#usize 4#usize = some 320#usize := by
    unfold Usize.checked_sub core.num.checked_sub_UScalar
    rw [AspisRefine.Parser.usize_sub_result 324#usize 4#usize 320#usize (by scalar_tac) (by scalar_tac)]
    rfl
  simp [pair_forest.split_pair_forest_terminal_bump_hints_v1,
    pair_forest.POOL_V1_PAIR_FOREST_TERMINAL_BUMP_HINT_BYTES,len,sub,
    core.slice.Slice.split_at,Slice.index_usize,wire,Array.to_slice,
    List.take_append,List.drop_append,lift,bind_tc_eq,
    List.take_of_length_le (by simp : request.val.length ≤ 320)]

#print axioms hint_split4
end AspisRefine.PoolHash4
end
