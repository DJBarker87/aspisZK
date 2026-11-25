import I3SumcheckHonest
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- After the ninth round the running sum is the last round polynomial at the last challenge,
and the final point is read through the same coordinate lines. -/
theorem sumcheck_terminal_invariant (sp : DigestPublic) (columns : QColumns)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (base : Nat → QM31Exact)
    (round : U32) (hround : round=9#u32)
    (point' : Array aspis_core.field.QM31 10#usize) (running' : aspis_core.field.QM31) (ch : QM31Exact)
    (er' : absQM31 running'=(roundOracleTerm(sp,columns,c,eta,coefficients,base,round)).eval ch)
    (eprefix' : ∀ i, i ≤ round.val → (selectorLine base round.val i).eval ch=absQM31 point'[i]!) :
    ∃ base2 : Nat → QM31Exact,
      (∀ i, i < 10 → (selectorLine base2 9 i).eval (absQM31 point'[9]!)=absQM31 point'[i]!) ∧
      absQM31 running'=(roundOracleTerm(sp,columns,c,eta,coefficients,base2,9#u32)).eval (absQM31 point'[9]!) := by
  subst hround
  have h9v : (9#u32).val = 9 := rfl
  have hch : ch = absQM31 point'[9]! := by
    have e := eprefix' 9 (by omega)
    simp only [h9v,selectorLine,ite_true,Polynomial.eval_X] at e
    exact e
  refine ⟨base,?_,?_⟩
  · intro i hi10
    rw [←hch]
    have e := eprefix' i (by omega)
    simpa only [h9v] using e
  · rw [←hch]
    exact er'

/-- The challenge just issued turns the earlier round's prefix into the later round's prefix. -/
theorem sumcheck_prefix_step (base : Nat → QM31Exact) (ch : QM31Exact) (r R : U32) (hR : R.val=r.val+1)
    (point point' : Array aspis_core.field.QM31 10#usize)
    (eprefix' : ∀ i, i ≤ r.val → (selectorLine base r.val i).eval ch=absQM31 point'[i]!) :
    ∀ j, j < R.val → (fun i => absQM31 point'[i]!) j = if j = r.val then ch else base j := by
  intro j hj
  have hj' : j ≤ r.val := by omega
  have e := eprefix' j hj'
  by_cases hjr : j = r.val
  · subst hjr
    simp only [selectorLine,ite_true,Polynomial.eval_X] at e
    simp only [ite_true]
    exact e.symm
  · simp only [selectorLine,hjr,ite_false,Polynomial.eval_C] at e
    simp only [hjr,ite_false]
    exact e.symm

#print axioms sumcheck_terminal_invariant
#print axioms sumcheck_prefix_step
end I3
