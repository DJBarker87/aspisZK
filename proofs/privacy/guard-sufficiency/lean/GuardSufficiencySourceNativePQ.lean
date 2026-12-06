import GuardSufficiencySourceSlots
import GuardSufficiencyPQLinear
import GuardSufficiencyPQCoefficientMap

/-! Actual canonical G/D source to the explicit native-layout column sum.
Balancing and all seven raw parts are retained. This is not yet the full
Balanced/sourcePrefix/native-search attachment of g112. -/
noncomputable section
namespace PTOP.GuardSufficiencySourceNativePQ
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord PTOP.EarlyRows
open PTOP.LateRowsPivot PTOP.SpecAttemptPivot
open PTOP.GuardSufficiencyGDSource PTOP.GuardSufficiencyGDBalance
open PTOP.GuardSufficiencySourceSlots PTOP.GuardSufficiencyPQBlock
open PTOP.GuardSufficiencyPQCoefficientMap
open scoped BigOperators
variable {K E Ch : Type} [Field K] [Field E] [Algebra K E]

def sourceRaw (pivot : Fin 10 → Bool) (c : PTOP.SpecAttempt.Public K E Ch 10 64 22) :
    Fin 7 → Fin 1024 → E := fun i j =>
  c.embedding (rawVector c.order
    (functionals c.order c.first pivot c.inactive c.alpha c.shift c.zx c.zy i) j)

/-- Actual sL, canonical aSource, the concrete linear select and the native
final/free-query/tail column formula. Every added binding is explicit. -/
theorem literal_selected_gd_native_sum (pivot : Fin 10 → Bool) (base : Subfield K)
    (c : PTOP.SpecAttempt.Public K E Ch 10 64 22)
    (pair : E ≃ₗ[K] (Fin 2 → K))
    (AddedGeometry : geo pivot c) (AddedEmbedding : c.embedding=algebraMap K E)
    (AddedDet : PTOP.GuardSufficiencyCompensation.determinant
      (pair (c.gamma^27)) (pair (c.gamma^28)) ≠ 0) (q : Fin 1024 → E) :
    PTOP.GuardSufficiencyPQLinear.select
      (fun i => c.embedding (c.cx i)) (fun i => c.embedding (c.cy i)) c.lx c.ly
      (slotsMap c.embedding c.gamma
        (sL pivot (PTOP.ConcreteSources.aSource base 10) c (gdA base c.order pair c.gamma q))) =
    ∑ j, balanceCoefficients c.order pivot c.inactive q j •
      flatColumn c.alpha0 c.alpha1 (weights pivot c) (sourceRaw pivot c)
        (fun i => c.embedding (c.cx i)) c.lx j := by
  rw [PTOP.GuardSufficiencyPQLinear.select_apply]
  rw [source_selected pivot (PTOP.ConcreteSources.aSource base 10) c AddedGeometry]
  rw [gd_source_coefficients pivot base c pair AddedEmbedding AddedDet]
  exact coefficientMap_sum c.alpha0 c.alpha1 (weights pivot c) (sourceRaw pivot c)
    (fun i => c.embedding (c.cx i)) c.lx (balanceCoefficients c.order pivot c.inactive q)

#print axioms literal_selected_gd_native_sum
end PTOP.GuardSufficiencySourceNativePQ
