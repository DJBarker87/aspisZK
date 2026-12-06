import GuardSufficiencySearch
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Pure square-chart core for the model's inverse-defined residuals.
The searched rank supplies invertibility; it is not an added premise.
No source section or guard-to-specification bridge is asserted here. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open PTOP.EndLink PTOP.GuardSufficiencySearch

theorem searched_inverse_reconstruct {f : Type*} [Field f] {n : Nat}
    (cols : Fin n → Fin n → f)
    (passed : (searchColumns (List.ofFn cols)).rank = n) (y : Fin n → f) :
    let A : Matrix (Fin n) (Fin n) f := fun i j => cols j i
    A.mulVec (A⁻¹.mulVec y) = y := by
  let A : Matrix (Fin n) (Fin n) f := fun i j => cols j i
  change A.mulVec (A⁻¹.mulVec y) = y
  rw [searchColumns_rank_ofFn] at passed
  have hA : (Matrix.of fun (i j : Fin n) => cols j i) = A := by
    ext i j
    rfl
  rw [hA] at passed
  have hr : A.rank = Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using passed
  have hs : Function.Surjective A.mulVec := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hr
  have hd : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp hs)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hd, Matrix.one_mulVec]

theorem searched_sum_reconstruct {f : Type*} [Field f] {n : Nat}
    (cols : Fin n → Fin n → f)
    (passed : (searchColumns (List.ofFn cols)).rank = n) (y : Fin n → f) :
    let A : Matrix (Fin n) (Fin n) f := fun i j => cols j i
    ∑ j, (A⁻¹.mulVec y) j • cols j = y := by
  have h := searched_inverse_reconstruct cols passed y
  apply funext
  intro i
  simpa only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm] using congrFun h i

/-- One column over the smallest odd prime field. This checks the generic
searched-chart proof before its 112-coordinate model consumer. -/
theorem smallest_searched_chart (y : Fin 1 → ZMod 3) :
    let A : Matrix (Fin 1) (Fin 1) (ZMod 3) := fun _ _ => 1
    A.mulVec (A⁻¹.mulVec y) = y :=
  searched_inverse_reconstruct (fun _ _ => 1) (by
    rw [searchColumns_rank_ofFn]
    have he : (Matrix.of fun (_ _ : Fin 1) => (1 : ZMod 3)) = 1 := by
      ext i j
      simp [Matrix.one_apply, Subsingleton.elim i j]
    rw [he]
    simp) y

#print axioms searched_inverse_reconstruct
#print axioms searched_sum_reconstruct
#print axioms smallest_searched_chart
end PTOP.GuardModel
