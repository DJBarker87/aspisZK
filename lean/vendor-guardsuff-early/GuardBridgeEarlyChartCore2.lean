import GuardSufficiencyEarly

/-! Pure core of the coefficient-one chart normalization. The ADDED field
condition is explicit. No source polynomial or native search equation is used. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyChartCore2
open PTOP.EarlyRows
open scoped BigOperators
variable {F : Type*} [Field F]

/-- The two free charts differ in which low coefficient they retain. -/
def tail (p : Wire F) : Free F := (p.2.1,p.2.2)

theorem fill_add (r s : F) (p q : Free F) :
    fill (r+s) (p+q) = fill r p + fill s q := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp only [fill,Prod.fst_add,Prod.snd_add,Pi.add_apply,Finset.sum_add_distrib]
      ring
    · rfl

theorem fill_smul (a r : F) (p : Free F) :
    fill (a*r) (a • p) = a • fill r p := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change a*r-2*(a*p.1)-(∑ i, a*p.2 i) = a*(r-2*p.1-∑ i,p.2 i)
      rw [← Finset.mul_sum]
      ring
    · rfl

/-- Boundary plus coefficients 1..27 determines coefficient zero only when
2 is nonzero. AddedTwoNonzero is a field condition, not source refinement. -/
theorem wire_tail_ext (AddedTwoNonzero : (2 : F) ≠ 0) (p q : Wire F)
    (boundary : wireBoundary p = wireBoundary q) (tails : tail p = tail q) : p=q := by
  have ht : p.2=q.2 := tails
  have hc : (2:F)*p.1=2*q.1 := by
    unfold wireBoundary at boundary
    rw [ht] at boundary
    linear_combination boundary
  exact Prod.ext (mul_left_cancel₀ AddedTwoNonzero hc) ht

/-- Compare boundary-consistent round records in coefficient-one coordinates. -/
theorem rounds_tail_ext (AddedTwoNonzero : (2 : F) ≠ 0)
    (n : Nat) (alpha : Fin n → F) (r : F) (p q : Rounds F n)
    (hp : boundaries n alpha r p=0) (hq : boundaries n alpha r q=0)
    (ht : ∀ i, tail (p i)=tail (q i)) : p=q := by
  induction n generalizing r with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have h0 : p 0=q 0 := wire_tail_ext AddedTwoNonzero _ _
      ((sub_eq_zero.mp (congrFun hp 0)).trans
        (sub_eq_zero.mp (congrFun hq 0)).symm) (ht 0)
    have hp' : boundaries n (fun i => alpha i.succ)
        (wireEval (p 0) (alpha 0)) (fun i => p i.succ)=0 :=
      funext (fun i => congrFun hp i.succ)
    have hq' : boundaries n (fun i => alpha i.succ)
        (wireEval (p 0) (alpha 0)) (fun i => q i.succ)=0 := by
      rw [h0]
      exact funext (fun i => congrFun hq i.succ)
    have hrest := ih (fun i => alpha i.succ) _ _ _ hp' hq' (fun i => ht i.succ)
    funext i
    exact Fin.cases h0 (fun j => congrFun hrest j) i

theorem decode_add (n : Nat) (alpha : Fin n → F) (r s : F)
    (p q : Fin n → Free F) :
    decodeRounds n alpha (r+s) (p+q) =
      decodeRounds n alpha r p + decodeRounds n alpha s q := by
  induction n generalizing r s with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fill_add r s (p 0) (q 0)
    · change decodeRounds n _ (wireEval (fill (r+s) ((p+q) 0)) (alpha 0)) _ j = _
      rw [show (p+q) 0=p 0+q 0 from rfl,fill_add,wireEval_add]
      exact congrFun (ih _ _ _ _ _) j

theorem decode_smul (n : Nat) (alpha : Fin n → F) (a r : F)
    (p : Fin n → Free F) :
    decodeRounds n alpha (a*r) (a • p) = a • decodeRounds n alpha r p := by
  induction n generalizing r with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact fill_smul a r (p 0)
    · change decodeRounds n _ (wireEval (fill (a*r) ((a • p) 0)) (alpha 0)) _ j = _
      rw [show (a • p) 0=a • p 0 from rfl,fill_smul,wireEval_smul]
      exact congrFun (ih _ _ _) j

#print axioms fill_add
#print axioms fill_smul
#print axioms wire_tail_ext
#print axioms rounds_tail_ext
#print axioms decode_add
#print axioms decode_smul
end PTOP.GuardBridgeEarlyChartCore2
