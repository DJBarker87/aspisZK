import AspisSemanticPoseidonInternalMaps
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

/-- The exact seven source reads used by the internal pair. -/
def stateInternalWeights (low : Array aspis_core.field.QM31 16#usize) :=
  Array.make 7#usize [(arrayAt low ⟨2,by scalar_tac⟩),(arrayAt low ⟨3,by scalar_tac⟩),(arrayAt low ⟨4,by scalar_tac⟩),(arrayAt low ⟨5,by scalar_tac⟩),(arrayAt low ⟨6,by scalar_tac⟩),(arrayAt low ⟨7,by scalar_tac⟩),(arrayAt low ⟨8,by scalar_tac⟩)]

/-- The exact seven even source constants. -/
def stateInternalEven :=
  Array.make 7#usize [(arrayAt aspis_statement.poseidon2.INTERNAL ⟨0,by scalar_tac⟩),(arrayAt aspis_statement.poseidon2.INTERNAL ⟨2,by scalar_tac⟩),(arrayAt aspis_statement.poseidon2.INTERNAL ⟨4,by scalar_tac⟩),(arrayAt aspis_statement.poseidon2.INTERNAL ⟨6,by scalar_tac⟩),(arrayAt aspis_statement.poseidon2.INTERNAL ⟨8,by scalar_tac⟩),(arrayAt aspis_statement.poseidon2.INTERNAL ⟨10,by scalar_tac⟩),(arrayAt aspis_statement.poseidon2.INTERNAL ⟨12,by scalar_tac⟩)]

/-- The exact seven odd source constants. -/
def stateInternalOdd :=
  Array.make 7#usize [(arrayAt aspis_statement.poseidon2.INTERNAL ⟨1,by scalar_tac⟩),(arrayAt aspis_statement.poseidon2.INTERNAL ⟨3,by scalar_tac⟩),(arrayAt aspis_statement.poseidon2.INTERNAL ⟨5,by scalar_tac⟩),(arrayAt aspis_statement.poseidon2.INTERNAL ⟨7,by scalar_tac⟩),(arrayAt aspis_statement.poseidon2.INTERNAL ⟨9,by scalar_tac⟩),(arrayAt aspis_statement.poseidon2.INTERNAL ⟨11,by scalar_tac⟩),(arrayAt aspis_statement.poseidon2.INTERNAL ⟨13,by scalar_tac⟩)]

theorem state_internal_weights_canon (low : Array aspis_core.field.QM31 16#usize)
    (hl : ∀ j, CanonQM31 (arrayAt low j)) :
    ∀ w ∈ (stateInternalWeights low).val, CanonQM31 w := by
  intro w hw
  simp only [stateInternalWeights,Array.make,Array.from_val,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with h | h | h | h | h | h | h <;> subst w <;>
    first | exact hl ⟨2,by scalar_tac⟩ | exact hl ⟨3,by scalar_tac⟩ | exact hl ⟨4,by scalar_tac⟩ | exact hl ⟨5,by scalar_tac⟩ | exact hl ⟨6,by scalar_tac⟩ | exact hl ⟨7,by scalar_tac⟩ | exact hl ⟨8,by scalar_tac⟩

theorem state_internal_even_canon : ∀ v ∈ stateInternalEven.val, CanonM31 v := by
  intro v hv
  simp only [stateInternalEven,Array.make,Array.from_val,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with h | h | h | h | h | h | h <;> subst v <;>
    first | exact state_internal_constant_bound 0 | exact state_internal_constant_bound 2 | exact state_internal_constant_bound 4 | exact state_internal_constant_bound 6 | exact state_internal_constant_bound 8 | exact state_internal_constant_bound 10 | exact state_internal_constant_bound 12

theorem state_internal_odd_canon : ∀ v ∈ stateInternalOdd.val, CanonM31 v := by
  intro v hv
  simp only [stateInternalOdd,Array.make,Array.from_val,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with h | h | h | h | h | h | h <;> subst v <;>
    first | exact state_internal_constant_bound 1 | exact state_internal_constant_bound 3 | exact state_internal_constant_bound 5 | exact state_internal_constant_bound 7 | exact state_internal_constant_bound 9 | exact state_internal_constant_bound 11 | exact state_internal_constant_bound 13

#print axioms state_internal_weights_canon
#print axioms state_internal_even_canon
#print axioms state_internal_odd_canon
end AspisRefine.Semantic
