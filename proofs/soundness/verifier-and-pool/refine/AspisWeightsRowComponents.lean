import AspisWeightsSelectedBridge
import AspisWeightsPointMle
import AspisWeightsCircleMle

/-! Semantic inactive-tensor and four-block Libra contracts, obtained from
the unchanged model. Source grouping and geometric optimisations remain open. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace AspisWeightsComponents
open AspisR1.RoundPairing AspisR1.RawFunctionalWeights
open AspisFuture.StageD AspisWeightsTensor AspisWeightsSelected
variable {E : Type} [Field E] [Fintype E]

theorem fold_row_eq_rowPart (r : List E) (hr : r.length = 6)
    (alpha0 alpha1 : E) (row : Fin 1024 → E) :
    foldAll (RingHom.id E) r (AspisAcceptance.natVec
      (dualFold (n := 64) alpha1 (dualFold (n := 256) alpha0 row))) 0 =
      rowPart (RingHom.id E) r alpha0 alpha1 row := by
  have h := fold_eq_weighted_probe (RingHom.id E) r hr alpha0 alpha1 0
    (fun _ => 0) (rowMap (RingHom.id E) row)
  have hw : AspisR1.FunctionalWeights.weights (fun _ => 0)
      (rowMap (RingHom.id E) row) (0 : E) = row := by
    funext i
    simp [AspisR1.FunctionalWeights.weights, AspisR1.FunctionalWeights.weightedMap,
      rowMap_single]
  rw [hw] at h
  simpa [AspisR1.FunctionalWeights.weightedMap, rowPart] using h

/-- Semantic columns computed by inactive_groups and its masks in the source. -/
def columns (r : List E) (row : Fin 1024 → E) (b a : Fin 4) : E :=
  ∑ j : Fin 64, eqw (RingHom.id E) r j.val *
    row (AspisR1.childIndex (AspisR1.childIndex j b) a)

def inactiveTensor (alpha0 alpha1 : E) (m : Fin 4 → Fin 4 → E) : E :=
  (quarter : E) * quarter * ∑ b : Fin 4, alpha1 ^ ((4 - b.val) % 4) *
    ∑ a : Fin 4, alpha0 ^ ((4 - a.val) % 4) * m b a

theorem rowPart_eq_inactiveTensor (r : List E) (alpha0 alpha1 : E)
    (row : Fin 1024 → E) :
    rowPart (RingHom.id E) r alpha0 alpha1 row =
      inactiveTensor alpha0 alpha1 (columns r row) := by
  rw [rowPart_eq_tensor]
  unfold inactiveTensor
  apply congrArg (fun z : E => (quarter : E) * quarter * z)
  simp only [columns, RingHom.id_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro j _
  ring

def libraBlock (alpha : Fin 10 → E) (alpha0 alpha1 : E) (j : Fin 64) : E :=
  dualFold (n := 64) alpha1 (dualFold (n := 256) alpha0
    (R0P.SemSource.libraWeight alpha)) j

theorem libraBlock_zero (alpha : Fin 10 → E) (alpha0 alpha1 : E)
    (j : Fin 64) (hj : 4 ≤ j.val) : libraBlock alpha alpha0 alpha1 j = 0 := by
  rw [libraBlock, dualFold_twice]
  have hz : ∀ b a : Fin 4,
      R0P.SemSource.libraWeight alpha
        (AspisR1.childIndex (AspisR1.childIndex j b) a) = 0 := by
    intro b a
    have hidx : 56 ≤ (AspisR1.childIndex (AspisR1.childIndex j b) a).val := by
      simp only [AspisR1.childIndex_val]
      omega
    simp only [R0P.SemSource.libraWeight, if_neg (by omega :
      ¬ (AspisR1.childIndex (AspisR1.childIndex j b) a).val < 28),
      if_neg (by omega : ¬ (AspisR1.childIndex (AspisR1.childIndex j b) a).val < 56)]
  simp only [hz, zero_mul, Finset.sum_const_zero, mul_zero]

def libraAt (r : List E) (alpha : Fin 10 → E) (alpha0 alpha1 : E) : E :=
  ∑ j : Fin 4, eqw (RingHom.id E) r j.val *
    libraBlock alpha alpha0 alpha1 ⟨j.val, by have := j.isLt; omega⟩

theorem fold_libra_eq_libraAt (r : List E) (hr : r.length = 6)
    (alpha : Fin 10 → E) (alpha0 alpha1 : E) :
    foldAll (RingHom.id E) r (AspisAcceptance.natVec
      (dualFold (n := 64) alpha1 (dualFold (n := 256) alpha0
        (R0P.SemSource.libraWeight alpha)))) 0 = libraAt r alpha alpha0 alpha1 := by
  rw [foldAll_zero_eq_sum, hr]
  change (∑ j ∈ Finset.range 64, _) = _
  rw [Finset.sum_range_add _ 4 60]
  have htail : (∑ j ∈ Finset.range 60,
      AspisAcceptance.natVec (libraBlock alpha alpha0 alpha1) (4 + j) *
        eqw (RingHom.id E) r (4 + j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j < 60 := Finset.mem_range.mp hj
    simp only [AspisAcceptance.natVec, dite_eq_left (by omega : 4 + j < 64)]
    rw [libraBlock_zero alpha alpha0 alpha1 _ (by simp)]
    exact zero_mul _
  change (∑ j ∈ Finset.range 4, _) +
    (∑ j ∈ Finset.range 60, AspisAcceptance.natVec (libraBlock alpha alpha0 alpha1) (4 + j) * _) = _
  rw [htail, add_zero, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val < 64 := by have := j.isLt; omega
  simp only [AspisAcceptance.natVec, dite_eq_left hj, libraAt]
  exact mul_comm _ _

#print axioms fold_row_eq_rowPart
#print axioms rowPart_eq_inactiveTensor
#print axioms libraBlock_zero
#print axioms fold_libra_eq_libraAt
end AspisWeightsComponents
