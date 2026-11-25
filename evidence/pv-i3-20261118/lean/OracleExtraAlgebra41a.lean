import OracleMatch41b
noncomputable section
open scoped BigOperators
namespace I3
open PTOP.EarlyRows PTOP.ProtocolRecords

theorem extraL_split41 {F : Type} [Field F] {n : Nat}
    (dc : Column F n →ₗ[F] Vec F 56) (a b : F) (v : Column F n) :
    extraL dc a b v =
      (∑ i : Fin 28, dc v ⟨i.val, by omega⟩ * a^i.val) +
      (∑ i : Fin 28, dc v ⟨28+i.val, by omega⟩ * b^i.val) := by
  simp only [extraL, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib]

#print axioms extraL_split41
end I3
