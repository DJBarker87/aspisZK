import Compat.PMFUniform
import Mathlib.Probability.Distributions.Uniform
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace V2.ZK
open scoped ENNReal
open PMF

/-- Reindexing the random tape by a permutation preserves its law. -/
theorem reindex {X Y : Type} [Fintype X] [Nonempty X] (e : X ≃ X) (f g : X → Y)
    (h : ∀ x, f x = g (e x)) :
    (uniformOfFintype X).map f = (uniformOfFintype X).map g := by
  classical
  refine PMF.ext fun y => ?_
  rw [map_apply, map_apply, ← e.tsum_eq (fun x => if y = g x then uniformOfFintype X x else 0)]
  exact tsum_congr fun x => by simp only [h, uniformOfFintype_apply]

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y] [Fintype X]

/-- The image can have positive codimension. Only the difference of offsets
    needs to be in the image of the random directions. -/
theorem shift (A : X →ₗ[K] Y) (b c : Y) (h : b - c ∈ LinearMap.range A) :
    (uniformOfFintype X).map (fun x => A x + b) =
      (uniformOfFintype X).map (fun x => A x + c) := by
  obtain ⟨d, hd⟩ := h
  apply reindex (Equiv.addRight d)
  intro x
  change A x + b = A (x + d) + c
  rw [map_add, hd, add_assoc, sub_add_cancel]

theorem linear_uniform [Fintype Y] (A : X →ₗ[K] Y) (h : Function.Surjective A) :
    (uniformOfFintype X).map A = uniformOfFintype Y := by
  classical
  let p := (uniformOfFintype X).map A
  have eq (y z : Y) : p y = p z := by
    obtain ⟨d, hd⟩ := h (z - y)
    unfold p
    rw [map_apply, map_apply, ← (Equiv.addRight d).tsum_eq
      (fun x => if z = A x then uniformOfFintype X x else 0)]
    refine tsum_congr fun x => ?_
    have iff : z = A (x + d) ↔ y = A x := by
      rw [map_add, hd, add_comm (A x), sub_add_eq_add_sub, eq_sub_iff_add_eq,
        add_right_inj]
    simp only [show (Equiv.addRight d) x = x + d from rfl, iff, uniformOfFintype_apply]
  refine PMF.ext fun y => ?_
  have total := p.tsum_coe
  rw [tsum_fintype, Finset.sum_congr rfl (fun z _ => eq z y), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at total
  rw [uniformOfFintype_apply]
  exact (ENNReal.inv_mul_cancel_left (a := (Fintype.card Y : ℝ≥0∞)) (b := p y)
    (by exact_mod_cast Fintype.card_ne_zero) (by simp)).symm.trans
    (by rw [total, mul_one])

/-- All coordinates, including dependent observations expressed in a basis,
    are sampled together from the same vector of coins. -/
theorem affine_uniform [Fintype Y] (A : X →ₗ[K] Y) (h : Function.Surjective A) (b : Y) :
    (uniformOfFintype X).map (fun x => A x + b) = uniformOfFintype Y := by
  rw [shift A b 0 (h _)]
  simpa using linear_uniform A h

theorem full_rank [Fintype K] {m n : ℕ} (A : (Fin n → K) →ₗ[K] (Fin m → K))
    (h : Module.finrank K (LinearMap.range A) = m) (b : Fin m → K) :
    (uniformOfFintype (Fin n → K)).map (fun x => A x + b) =
      uniformOfFintype (Fin m → K) := by
  apply affine_uniform
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_of_le_of_finrank_eq le_top
  simp [h]

#print axioms reindex
#print axioms shift
#print axioms linear_uniform
#print axioms affine_uniform
#print axioms full_rank
end V2.ZK
