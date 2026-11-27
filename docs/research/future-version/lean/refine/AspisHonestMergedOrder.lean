import AspisHonestSparseLeaves

/-! A successful sampler may choose these distinct full and folded indices.
The unchanged frozen sorting program preserves their order, symbolically. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestMergedOrder
open AspisR1 AspisR1.OraclePortSelectedDraft
attribute [local instance] Classical.propDecidable

def queries : Fin 22 → Fin 262144 := fun i => ⟨4*i.val, by omega⟩

theorem index_read (kind pos : Nat) (hp : pos < 22) :
    index queries kind pos = if kind = 2 then pos else 4*pos := by
  simp only [index, queries, Nat.mod_eq_of_lt hp]
  split_ifs <;> omega

theorem indices_strict (kind : Nat) :
    ((List.range 22).map (index queries kind)).Pairwise (· < ·) := by
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range (n := 22))
  intro a b ha hb hab
  rw [index_read kind a (List.mem_range.mp ha), index_read kind b (List.mem_range.mp hb)]
  split_ifs <;> omega

theorem frozen_order (kind : Nat) : AspisOneTx.sortedAll queries kind = List.range 22 := by
  unfold AspisOneTx.sortedAll
  apply List.mergeSort_of_pairwise
  apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range (n := 22))
  intro a b ha hb hab
  have lt : index queries kind a < index queries kind b := by
    rw [index_read kind a (List.mem_range.mp ha), index_read kind b (List.mem_range.mp hb)]
    split_ifs <;> omega
  exact decide_eq_true (Or.inl lt)

theorem indices_shape (kind : Nat) :
    let is := (AspisOneTx.sortedAll queries kind).map (index queries kind)
    is ≠ [] ∧ is.length ≤ 22 ∧ is.Pairwise (· < ·) ∧
      (∀ i ∈ is, i < 262144) ∧ (kind = 2 → ∀ i ∈ is, i < 65536) := by
  rw [frozen_order]
  refine ⟨?_, ?_, indices_strict kind, ?_, ?_⟩
  · intro he
    have hl := congrArg List.length he
    simp only [List.length_map, List.length_range, List.length_nil] at hl
    omega
  · simp only [List.length_map, List.length_range]; omega
  · intro i hi
    obtain ⟨pos, hp, rfl⟩ := List.mem_map.mp hi
    rw [index_read kind pos (List.mem_range.mp hp)]
    have := List.mem_range.mp hp
    split_ifs <;> omega
  · intro hk i hi
    obtain ⟨pos, hp, rfl⟩ := List.mem_map.mp hi
    rw [index_read kind pos (List.mem_range.mp hp), if_pos hk]
    have := List.mem_range.mp hp
    omega

#print axioms index_read
#print axioms indices_strict
#print axioms frozen_order
#print axioms indices_shape
end AspisRefine.HonestMergedOrder
