import GuardSufficiencyRoundUpper
import EndRecord

/-! Sparse pivots for the actual fold functionals. These lemmas concern the
specified psi transform and polynomial rows, with no source or rank premise.
They do not identify the physical producer's coordinates. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardSufficiencyFoldPivots
open PTOP.ProtocolRecords PTOP.FoldCoset PTOP.EndRecord
open PTOP.GuardSufficiencyRoundUpper
variable {E : Type*} [Field E]

theorem boundary_eval (a b e : E) :
    ∃ r : Vec E 7, boundaryV r = b ∧ evalV a r = e := by
  obtain ⟨r,hb,he⟩ := sum_eval_onto a b e
  refine ⟨r,hb,?_⟩
  change (∑ i : Fin 7, r i * a^i.val) = e
  change (∑ i : Fin 7, a^i.val * r i) = e at he
  simpa only [mul_comm] using he

/-- A chosen inverse-transform row and challenge evaluation cannot coincide
when x*x differs from z. At most two free channels are needed. -/
theorem channel_pair (x z a b e : E) (hx : x*x ≠ z) :
    ∃ h : Vec E 4,
      h 0+x*h 1+z*h 2+x*z*h 3 = b ∧
      (∑ i : Fin 4, a^i.val*h i) = e := by
  by_cases ha : a = x
  · subst a
    have hd : x^2-z ≠ 0 := sub_ne_zero.mpr (by simpa only [pow_two] using hx)
    let t := (e-b)/(x^2-z)
    refine ⟨![b-z*t,0,t,0],?_,?_⟩
    · change b-z*t+x*0+z*t+x*z*0 = b
      ring
    · simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
        Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero,
        mul_zero,add_zero,pow_zero,one_mul]
      have ht : (x^2-z)*t = e-b := mul_div_cancel₀ (e-b) hd
      linear_combination ht
  · have hd : a-x ≠ 0 := sub_ne_zero.mpr ha
    let t := (e-b)/(a-x)
    refine ⟨![b-x*t,t,0,0],?_,?_⟩
    · change b-x*t+x*t+z*0+x*z*0 = b
      ring
    · simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
        Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.sum_univ_zero,
        mul_zero,add_zero,pow_zero,one_mul,pow_one]
      have ht : (a-x)*t = e-b := mul_div_cancel₀ (e-b) hd
      linear_combination ht

theorem circle_separates (x y : E) (hc : x*x+y*y=1)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    x*x ≠ cheb x ∧ y*y ≠ -cheb x := by
  constructor
  · intro he
    have hz : y*y=0 := by unfold cheb at he; linear_combination hc+he
    exact hy (mul_self_eq_zero.mp hz)
  · intro he
    have hz : x*x=0 := by unfold cheb at he; linear_combination he-hc
    exact hx (mul_self_eq_zero.mp hz)

/-- The selected first-fold wire and second-fold equation give two pivots
at every fold challenge. No query-distinctness or nonzero challenge premise. -/
theorem query_pair (x y a : E) (s : Fin 4)
    (hc : x*x+y*y=1) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : cheb x ≠ 0) (h2 : (2:E) ≠ 0) (b e : E) :
    ∃ v : Vec E 4, v s = b ∧
      (∑ i : Fin 4, a^i.val * psi x y (cheb x) v i) = e := by
  have h4 : (4:E) ≠ 0 := by
    have hh : (4:E) = 2*2 := by ring
    rw [hh]
    exact mul_ne_zero h2 h2
  have sep := circle_separates x y hc hx hy
  have negsquare (t : E) : (-t)*(-t) = t*t := by ring
  fin_cases s
  · obtain ⟨h,hb,he⟩ := channel_pair x (cheb x) a b e sep.1
    exact ⟨psiInverse x y (cheb x) h,hb,by rw [psi_inverse x y (cheb x) h hx hy hz h2 h4]; exact he⟩
  · obtain ⟨h,hb,he⟩ := channel_pair (-x) (cheb x) a b e (by rw [negsquare]; exact sep.1)
    refine ⟨psiInverse x y (cheb x) h,?_,?_⟩
    · change h 0-x*h 1+cheb x*h 2-x*cheb x*h 3=b
      linear_combination hb
    · rw [psi_inverse x y (cheb x) h hx hy hz h2 h4]
      exact he
  · obtain ⟨h,hb,he⟩ := channel_pair (-y) (-cheb x) a b e (by rw [negsquare]; exact sep.2)
    refine ⟨psiInverse x y (cheb x) h,?_,?_⟩
    · change h 0-y*h 1-cheb x*h 2+y*cheb x*h 3=b
      linear_combination hb
    · rw [psi_inverse x y (cheb x) h hx hy hz h2 h4]
      exact he
  · obtain ⟨h,hb,he⟩ := channel_pair y (-cheb x) a b e sep.2
    refine ⟨psiInverse x y (cheb x) h,?_,?_⟩
    · change h 0+y*h 1-cheb x*h 2-y*cheb x*h 3=b
      linear_combination hb
    · rw [psi_inverse x y (cheb x) h hx hy hz h2 h4]
      exact he

#print axioms boundary_eval
#print axioms channel_pair
#print axioms circle_separates
#print axioms query_pair
end PTOP.GuardSufficiencyFoldPivots
