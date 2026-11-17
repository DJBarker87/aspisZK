import AspisPinnedQueryContinuation

/-! The selected list passes the model's strict query decoder in its original
order. This is independent of the earlier transcript attachment. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Pinned
open AspisR1
attribute [local instance] Classical.propDecidable

theorem query_numbers_valid : queryNumbers.Nodup ∧ queryNumbers.length = 22 ∧
    ∀ x ∈ queryNumbers, x < 262144 := by
  simp [queryNumbers, List.nodup_cons]

theorem query_numbers_decode : LiteralQueryRead.decode queryNumbers = some pinnedQueries := by
  rw [LiteralQueryRead.decode, dite_eq_left query_numbers_valid]
  congr 1
  funext j
  apply Fin.ext
  fin_cases j <;> rfl

theorem pinned_queries_injective : Function.Injective pinnedQueries :=
  (LiteralQueryRead.decode_success queryNumbers pinnedQueries query_numbers_decode).2

#print axioms query_numbers_valid
#print axioms query_numbers_decode
#print axioms pinned_queries_injective
end AspisRefine.Pinned
