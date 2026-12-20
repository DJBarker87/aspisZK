import P10.Fibre
import P7.Rank

noncomputable section
namespace V2.ZK.Concrete.Fibre
open Sound MvPolynomial Dependence
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false

variable {K E : Type} [Field K] [Field E] [Algebra K E] {n m l r d : ℕ}

/-- Project the coefficients of an extension-field determinant. Evaluation
commutes with this projection at points over the smaller field. -/
theorem descend (f : MvPolynomial (Fin n) E) (L : E →ₗ[K] K) :
    ∃ g : MvPolynomial (Fin n) K, g.totalDegree ≤ f.totalDegree ∧
      ∀ x : Fin n → K, eval x g = L (eval (algebraMap K E ∘ x) f) := by
  refine ⟨∑ s ∈ f.support, monomial s (L (MvPolynomial.coeff s f)),?_,?_⟩
  · apply totalDegree_finsetSum_le
    exact fun s hs => (totalDegree_monomial_le s _).trans (le_totalDegree hs)
  · intro x
    conv_rhs => rw [as_sum f]
    rw [map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [eval_monomial,eval_monomial]
    have step (a : E) (b : K) : L (a * algebraMap K E b) = L a * b := by
      rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
    simp only [Finsupp.prod,Function.comp_apply,← map_pow,← map_prod,step]

/-- One left row transformation at each successful draw. The certificate
uses pointwise products at one test input, which need not be a draw. -/
structure Cleared {A : Type} (good : A → Prop) (x : A → Fin n → K)
    (B : A → Matrix (Fin m) (Fin l) E) (r d : ℕ) where
  rows : Fin r → Fin m
  cols : Fin r → Fin l
  P : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) E)
  deg : Fin r → ℕ
  degrees : ∀ i j, (P i j).totalDegree ≤ deg i
  budget : ∑ i, deg i ≤ d
  clearRows : ∀ a, good a → ∃ T : Matrix (Fin r) (Fin r) E,
    (eval (algebraMap K E ∘ x a)).mapMatrix P = T * (B a).submatrix rows cols
  u : Fin n → K
  inverse : Matrix (Fin r) (Fin r) E
  product : ∀ i j, ∑ k, eval (algebraMap K E ∘ u) (P i k) * inverse k j =
    if i = j then 1 else 0

variable {A : Type} {good : A → Prop} {x : A → Fin n → K}
  {B : A → Matrix (Fin m) (Fin l) E} (c : Cleared good x B r d)

theorem testValue : eval (algebraMap K E ∘ c.u) c.P.det ≠ 0 := by
  have prod : (eval (algebraMap K E ∘ c.u)).mapMatrix c.P * c.inverse = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact c.product i j
  have h := congrArg Matrix.det prod
  rw [Matrix.det_mul,Matrix.det_one] at h
  rw [RingHom.map_det]
  intro z
  rw [z,zero_mul] at h
  exact zero_ne_one h

include c in
theorem screen : ∃ f : MvPolynomial (Fin n) K, f ≠ 0 ∧ f.totalDegree ≤ d ∧
    ∀ a, good a → eval (x a) f ≠ 0 → Minor (B a) r := by
  obtain ⟨L,h⟩ := Module.Projective.exists_dual_ne_zero K (testValue c)
  obtain ⟨f,deg,e⟩ := descend c.P.det L
  refine ⟨f,?_,deg.trans ((Honest.degreeRows c.P c.deg c.degrees).trans c.budget),?_⟩
  · intro z
    apply h
    rw [← e c.u,z,map_zero]
  intro a ok nz
  obtain ⟨T,t⟩ := c.clearRows a ok
  refine ⟨c.rows,c.cols,fun z => nz ?_⟩
  rw [e,RingHom.map_det,t,Matrix.det_mul,z,mul_zero,map_zero]

#print axioms descend
#print axioms testValue
#print axioms screen
end V2.ZK.Concrete.Fibre
