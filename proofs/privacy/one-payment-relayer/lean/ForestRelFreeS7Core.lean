import CompilerRowFrameValueLoop24

/-! The relayer pin's public `pool_v1_pair_forest_relation_free_mask_cell_v1` wraps the
earlier private `forest_cell_is_relation_free` body in two range tests (row and column
inside the trace). This core proves that a `true` answer of the new function yields the
earlier body's `true` answer, so the earlier case analyses apply unchanged. -/
noncomputable section
namespace I2.ForestRelFreeS7Core
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-- The body of the earlier private function, verbatim. -/
def oldBody (row column : Usize) : Result Bool := do
  let b ← pair_forest_hiding.forest_poseidon_row row
  if b then
    let i ← row % pair_tree_profile.POOL_V1_PAIR_TRACE_BLOCK_ROWS
    ok (i >= pair_tree_hiding.POOL_V1_PAIR_RELATION_FREE_PADDING_LOCAL_ROW_START_V1)
  else
    let b1 ← pair_forest_hiding.forest_aux_cell_is_used row column
    ok (¬ b1)

theorem old_of_new (row column : Usize)
    (h : pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1 row column = ok true) :
    oldBody row column = ok true := by
  unfold pair_forest_hiding.pool_v1_pair_forest_relation_free_mask_cell_v1 at h
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  split at h
  · simp at h
  · split at h
    · simp at h
    · exact h

#print axioms old_of_new
end I2.ForestRelFreeS7Core
end
