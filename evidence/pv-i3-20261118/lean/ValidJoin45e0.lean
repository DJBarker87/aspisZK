import ValidJoin45a

noncomputable section
open scoped BigOperators
namespace I3
open PTOP.EarlyRows PTOP.ProtocolRecords

/-- Generic projection lemma keeps concrete field instances opaque. -/
theorem extraL_apply45 {F : Type} [Field F] {n : Nat}
    (dc : Column F n →ₗ[F] Vec F 56) (a b : F) (v : Column F n) :
    extraL dc a b v = ∑ i : Fin 28,
      ((dc v ⟨i.val, by omega⟩)*a^i.val + (dc v ⟨28+i.val, by omega⟩)*b^i.val) := rfl

#print axioms extraL_apply45
end I3
