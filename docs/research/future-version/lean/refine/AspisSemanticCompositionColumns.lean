import AspisSemanticCompositionRead
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.pool_v1.pair_forest_semantic_terminal

private theorem result_of_spec {α : Type} (m : Result α) (p : α → Prop)
    (hm : WP.spec m p) : ∃ a, m=.ok a ∧ p a := by
  cases h : m with
  | ret a => exact ⟨a,rfl,by simpa [h] using hm⟩
  | vis e k => simp [h] at hm
  | div => simp [h] at hm

theorem selected_h1_column : SELECTED_H1_COLUMN=.ok 26#usize := by
  obtain ⟨a,ha,ea⟩ := result_of_spec _ _ (UScalar.add_spec (x:=16#usize) (y:=10#usize) (by scalar_tac))
  have e : a=26#usize := by apply UScalar.val_eq_imp; scalar_tac
  subst a
  simpa only [SELECTED_H1_COLUMN,POOL_V1_PAIR_FOREST_TERMINAL_C1_COLUMNS_V1,
    aspis_core.state_only_hiding.STATE_ONLY_HIDING_MASK_ONLY_C1_COLUMNS] using ha

theorem selected_g_column : SELECTED_G_COLUMN=.ok 27#usize := by
  obtain ⟨a,ha,ea⟩ := result_of_spec _ _ (UScalar.add_spec (x:=26#usize) (y:=1#usize) (by scalar_tac))
  have e : a=27#usize := by apply UScalar.val_eq_imp; scalar_tac
  subst a
  simpa only [SELECTED_G_COLUMN,selected_h1_column,bind_ok] using ha

#print axioms selected_h1_column
#print axioms selected_g_column
end AspisRefine.Semantic
