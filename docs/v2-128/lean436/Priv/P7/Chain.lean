import P6.Failure
import Mathlib.Algebra.MvPolynomial.Polynomial

noncomputable section
namespace V2.ZK.Honest
open MvPolynomial
open scoped Classical

variable {A K E : Type} [Fintype A] [Field K] {p : PMF A}
  {n d D : ℕ} {a : ℝ}

/-- Append a univariate test to the list of coefficient tests. -/
theorem appendTest (s : Screen p K E n d a) (c : Chain s)
    (other : A → E) (point : A → K) (test : E → Polynomial K) (r : ℕ)
    (small : ∀ z, (test z).natDegree ≤ r) (budget : d+r ≤ D)
    (fresh : ∀ g : E → K, chance p (fun i => g (other i) = point i) ≤ a)
    (prev : ∀ i, (test (other i)).coeff r = c.state (Fin.last n) i) :
    ∃ t : Screen p K E (n+1) D a, ∃ b : Chain t,
      ∀ i, b.state (Fin.last (n+1)) i = (test (other i)).eval (point i) := by
  let t : Screen p K E (n+1) D a := {
    degree := Fin.snoc s.degree r
    total := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc,Fin.snoc_last]
      exact (Nat.add_le_add_right s.total _).trans budget
    other := Fin.snoc s.other other
    point := Fin.snoc s.point point
    test := Fin.snoc s.test test
    small := by
      intro j
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using small
      | cast j => simpa only [Fin.snoc_castSucc] using s.small j
    fresh := by
      intro j
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using fresh
      | cast j => simpa only [Fin.snoc_castSucc] using s.fresh j }
  let last := fun i => (test (other i)).eval (point i)
  have first : (Fin.snoc c.state last : Fin (n+2) → A → K) 0 = c.state 0 := by
    simpa only [Fin.castSucc_zero] using (Fin.snoc_castSucc (α := fun _ => A → K) last c.state (0 : Fin (n+1)))
  refine ⟨t,⟨Fin.snoc c.state last,by rw [first]; exact c.initial,Fin.snoc c.index r,?_,?_⟩,?_⟩
  · intro j i
    cases j using Fin.lastCases with
    | last => simpa only [t,Fin.snoc_last,Fin.snoc_castSucc] using prev i
    | cast j => simpa only [t,Fin.snoc_castSucc] using c.coeff j i
  · intro j i
    cases j using Fin.lastCases with
    | last => simp only [t,Fin.snoc_last,Fin.succ_last,last]
    | cast j => simpa only [t,Fin.snoc_castSucc,Fin.succ_castSucc] using c.step j i
  · intro i
    simp only [Fin.snoc_last,last]

theorem specialise (f : MvPolynomial (Fin (n+1)) K) (x : Fin (n+1) → K) :
    ((finSuccEquiv K n f).map (eval (Fin.tail x))).eval (x 0) = eval x f := by
  have h := eval_polynomial_eval_finSuccEquiv (x := Fin.tail x) f (C (x 0))
  rw [eval_C,show Fin.cases (x 0) (Fin.tail x) = x by
    funext i; cases i using Fin.cases <;> rfl] at h
  rw [Polynomial.eval_map,← h,← Polynomial.eval₂_at_apply,eval_C]

#print axioms appendTest
#print axioms specialise
end V2.ZK.Honest
