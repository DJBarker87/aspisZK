import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Polynomial LinearMap Module
noncomputable section
namespace V2.ZK

variable {F : Type} [Field F] {n : ℕ}

/-- Choose mask directions in coordinates where the constant matrix is I. -/
def pencil (L : Module.End F (Fin n → F)) : F[X] :=
  Matrix.det ((X : F[X]) • (toMatrix' L).map C +
    (1 : Matrix (Fin n) (Fin n) F).map C)

theorem pencil_spec (L : Module.End F (Fin n → F)) :
    (pencil L).natDegree ≤ n ∧ pencil L ≠ 0 ∧
    ∀ z : F, (pencil L).eval z ≠ 0 →
      finrank F (range (z • L + LinearMap.id)) = n := by
  refine ⟨by simpa only [pencil, Fintype.card_fin] using natDegree_det_X_add_C_le (toMatrix' L) 1,
    ?_, ?_⟩
  · intro h
    have e := coeff_det_X_add_C_zero (toMatrix' L) 1
    rw [← pencil, h, coeff_zero, Matrix.det_one] at e
    exact zero_ne_one e
  intro z hz
  have he : (pencil L).eval z = LinearMap.det (z • L + LinearMap.id) := by
    rw [← det_toMatrix']
    unfold pencil
    rw [map_add, map_smul, toMatrix'_id, ← coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [mul_comm _ z, Matrix.one_apply, Matrix.one_apply]
    split <;> simp
  rw [he] at hz
  have inj := LinearMap.ker_eq_bot.mp (not_ne_iff.mp (mt det_eq_zero_iff_ker_ne_bot.mpr hz))
  rw [finrank_range_of_inj inj]
  simp

#print axioms pencil_spec
end V2.ZK
