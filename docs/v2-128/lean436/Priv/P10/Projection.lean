import Priv.P9.Publication
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace V2.ZK.Concrete.Fibre
open Sound MvPolynomial Dependence
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

abbrev Nodes := Fin 21 → M
abbrev Poly := MvPolynomial (Fin 21) M
variable {K : Type} [Field K] [Algebra M K] {n m r : ℕ}

/-- Each entry, with the non-line draws fixed, is a base polynomial
times a constant in the field of the matrix. -/
def Entry (f : Nodes → K) :=
  ∃ (z : K) (g : Poly), g.totalDegree ≤ 255 ∧ ∀ x, f x = eval x g • z

theorem constant (z : K) : Entry (fun _ => z) :=
  ⟨z,1,by rw [totalDegree_one]; decide,by simp⟩

theorem projectDet (A : Nodes → Matrix (Fin r) (Fin r) K)
    (entry : ∀ i j, Entry (fun x => A x i j)) (L : K →ₗ[M] M) :
    ∃ g : Poly, g.totalDegree ≤ r * 255 ∧ ∀ x, eval x g = L (A x).det := by
  choose c p hp he using entry
  let v := fun σ : Equiv.Perm (Fin r) =>
    (Int.cast (Equiv.Perm.sign σ : ℤ) : K) * ∏ i, c (σ i) i
  let g := fun σ : Equiv.Perm (Fin r) => ∏ i, p (σ i) i
  refine ⟨∑ σ, C (L (v σ)) * g σ,?_,?_⟩
  · apply totalDegree_finsetSum_le
    intro σ _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_finsetProd _ _).trans
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp (σ i) i))
  · intro x
    rw [map_sum,Matrix.det_apply',map_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [map_mul,eval_C,he,Algebra.smul_def,Finset.prod_mul_distrib,← map_prod]
    have hv : ∀ a : M, L (algebraMap M K a * v σ) = a * L (v σ) := fun a => by
      rw [← Algebra.smul_def,map_smul,smul_eq_mul]
    unfold g
    rw [mul_left_comm,mul_comm (L _)]
    exact (hv _).symm

theorem witness (A : Nodes → Matrix (Fin n) (Fin m) K)
    (entry : ∀ i j, Entry (fun x => A x i j))
    (u : Nodes) (ok : Minor (A u) r) :
    ∃ g : Poly, g ≠ 0 ∧ g.totalDegree ≤ r * 255 ∧
      ∀ x, eval x g ≠ 0 → Minor (A x) r := by
  obtain ⟨rows,cols,h⟩ := ok
  obtain ⟨L,hl⟩ := Module.Projective.exists_dual_ne_zero M h
  obtain ⟨g,hg,e⟩ := projectDet (fun x => (A x).submatrix rows cols)
    (fun i j => entry _ _) L
  refine ⟨g,?_,hg,fun x hx => ⟨rows,cols,?_⟩⟩
  · intro z
    apply hl
    rw [← e u,z,map_zero]
  · intro z
    apply hx
    rw [e x,z,map_zero]

#print axioms constant
#print axioms projectDet
#print axioms witness
end V2.ZK.Concrete.Fibre
