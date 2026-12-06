import GuardSufficiencyCompensation
import TypedSpecPivot

/-! The source batch retains both G and D coordinates under G4c's determinant.
This supplies the field-level separation needed for the actual physical
factorization. Its K-basis and gamma-entry identities remain named dictionaries. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardSufficiencyGammaSeparation
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.TypedSpecPivot PTOP.EndLink
open PTOP.GuardSufficiencyCompensation
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Pure two-coordinate injectivity, with no numeric matrix reduction. -/
theorem two_coordinate_zero (g d : Fin 2 → K) (a b : K)
    (AddedDet : determinant g d ≠ 0)
    (h0 : a*g 0+b*d 0=0) (h1 : a*g 1+b*d 1=0) : a=0 ∧ b=0 := by
  have ha : a*determinant g d=0 := by
    calc
      _ = d 1*(a*g 0+b*d 0)-d 0*(a*g 1+b*d 1) := by
        unfold determinant
        ring
      _ = 0 := by rw [h0,h1]; ring
  have hb : b*determinant g d=0 := by
    calc
      _ = g 0*(a*g 1+b*d 1)-g 1*(a*g 0+b*d 0) := by
        unfold determinant
        ring
      _ = 0 := by rw [h0,h1]; ring
  exact ⟨(mul_eq_zero.mp ha).resolve_right AddedDet,
    (mul_eq_zero.mp hb).resolve_right AddedDet⟩

theorem gamma_pair_zero (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E) (a b : K)
    (AddedDet : determinant (pair (gamma^27)) (pair (gamma^28)) ≠ 0)
    (hs : gamma^27*algebraMap K E a+gamma^28*algebraMap K E b=0) : a=0 ∧ b=0 := by
  have hs' : a • gamma^27+b • gamma^28=0 := by
    simpa only [Algebra.smul_def,mul_comm] using hs
  have hp : a • pair (gamma^27)+b • pair (gamma^28)=0 := by
    simpa only [map_add,map_smul,map_zero] using congrArg pair hs'
  exact two_coordinate_zero _ _ a b AddedDet (congrFun hp 0) (congrFun hp 1)

/-- The zero-u and zero-M premises leave only physical lanes27/28. -/
theorem only_GD (v : Fin 29 → K)
    (AddedZeroU : ∀ i, v (uLane i)=0)
    (AddedZeroM : ∀ j, v (mLane j)=0)
    (l : Fin 29) (h27 : l ≠ 27) (h28 : l ≠ 28) : v l=0 := by
  by_cases ht : l.val<16
  · have hi : uLane (⟨l.val,by omega⟩:Fin 17)=l := by simp [uLane,ht]
    rw [← hi]
    exact AddedZeroU _
  · by_cases hm : l.val<26
    · have hi : mLane (⟨l.val-16,by omega⟩:Fin 10)=l := by
        apply Fin.ext
        simp only [mLane]
        omega
      rw [← hi]
      exact AddedZeroM _
    · have hl : l=26 := by
        apply Fin.ext
        have hn27 : l.val ≠ 27 := fun h => h27 (Fin.ext h)
        have hn28 : l.val ≠ 28 := fun h => h28 (Fin.ext h)
        omega
      subst l
      simpa [uLane] using AddedZeroU 16

theorem batch_two_lanes (gamma : E) (v : Fin 29 → K)
    (AddedZeroU : ∀ i, v (uLane i)=0)
    (AddedZeroM : ∀ j, v (mLane j)=0) :
    (∑ l : Fin 29, gamma^l.val*algebraMap K E (v l)) =
      gamma^27*algebraMap K E (v 27)+gamma^28*algebraMap K E (v 28) := by
  have he : (∑ l ∈ ({27,28}:Finset (Fin 29)), gamma^l.val*algebraMap K E (v l)) =
      ∑ l : Fin 29, gamma^l.val*algebraMap K E (v l) := by
    apply Finset.sum_subset (by intro _ _; exact Finset.mem_univ _)
    intro l _ hn
    have h27 : l ≠ 27 := by intro h; apply hn; simp [h]
    have h28 : l ≠ 28 := by intro h; apply hn; simp [h]
    rw [only_GD v AddedZeroU AddedZeroM l h27 h28,map_zero,mul_zero]
  rw [← he]
  simp

/-- G4c separates the two remaining source lanes after known M/u contributions
are removed. This is an actual batching formula, not a physical factor premise. -/
theorem batch_zero_lanes (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E)
    (v : Fin 29 → K)
    (AddedDet : determinant (pair (gamma^27)) (pair (gamma^28)) ≠ 0)
    (AddedZeroU : ∀ i, v (uLane i)=0)
    (AddedZeroM : ∀ j, v (mLane j)=0)
    (AddedZeroBatch : (∑ l : Fin 29, gamma^l.val*algebraMap K E (v l))=0) : v=0 := by
  rw [batch_two_lanes gamma v AddedZeroU AddedZeroM] at AddedZeroBatch
  obtain ⟨hg,hd⟩ := gamma_pair_zero pair gamma _ _ AddedDet AddedZeroBatch
  funext l
  by_cases h27 : l=27
  · subst l
    exact hg
  · by_cases h28 : l=28
    · subst l
      exact hd
    · exact only_GD v AddedZeroU AddedZeroM l h27 h28

theorem guard4_batch_zero {f : Type*} [Field f] (g : GuardMatrices f K E)
    (pair : E ≃ₗ[K] (Fin 2 → K)) (gamma : E) (v : Fin 29 → K)
    (AddedGamma27 : pair (gamma^27)=g.gamma27)
    (AddedGamma28 : pair (gamma^28)=g.gamma28)
    (AddedZeroU : ∀ i, v (uLane i)=0)
    (AddedZeroM : ∀ j, v (mLane j)=0)
    (AddedZeroBatch : (∑ l : Fin 29, gamma^l.val*algebraMap K E (v l))=0)
    (passed : G4c g) : v=0 := by
  apply batch_zero_lanes pair gamma v _ AddedZeroU AddedZeroM AddedZeroBatch
  rw [AddedGamma27,AddedGamma28]
  exact passed

#print axioms two_coordinate_zero
#print axioms gamma_pair_zero
#print axioms only_GD
#print axioms batch_two_lanes
#print axioms batch_zero_lanes
#print axioms guard4_batch_zero
end PTOP.GuardSufficiencyGammaSeparation
