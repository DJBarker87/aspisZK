import I3InterpolateStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option linter.unusedSimpArgs false

theorem rootStage_eval_self (i j : Nat) :
    (rootStage i j).eval (i : M31Exact) = denomStage i j := by
  induction j with
  | zero => simp only [rootStage,denomStage,Polynomial.eval_one]
  | succ j ih =>
    by_cases he : i=j
    · simpa only [rootStage,denomStage,ite_eq_left he] using ih
    · simp only [rootStage,denomStage,ite_eq_right he,Polynomial.eval_mul,
        Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,ih]

theorem rootStage_eval_other (i j k : Nat) (hk : k<j) (hne : k≠i) :
    (rootStage i j).eval (k : M31Exact) = 0 := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · rw [rootStage,ite_eq_left he]
      exact ih (by omega)
    · rw [rootStage,ite_eq_right he,Polynomial.eval_mul,Polynomial.eval_sub,
        Polynomial.eval_X,Polynomial.eval_C]
      by_cases hkj : k=j
      · subst k
        rw [sub_self,mul_zero]
      · rw [ih (by omega),zero_mul]

theorem qnodes_distinct : Function.Injective (fun i : Fin 28 => (i.val : QM31Exact)) := by
  intro i j hij
  have hm : baseToQ (i.val : M31Exact) = baseToQ (j.val : M31Exact) := by simpa using hij
  exact nodes_distinct (baseToQ.injective hm)

theorem interpolationTerm_eval (i k : Fin 28) (v : QM31Exact) :
    (interpolationTerm i.val v).eval (k.val : QM31Exact) = if i=k then v else 0 := by
  have hm : ((rootStage i.val 28).map baseToQ).eval (k.val : QM31Exact) =
      baseToQ ((rootStage i.val 28).eval (k.val : M31Exact)) := by
    simpa only [map_natCast] using Polynomial.eval_map_apply (f:=baseToQ) (p:=rootStage i.val 28) (k.val : M31Exact)
  unfold interpolationTerm
  rw [Polynomial.eval_mul,Polynomial.eval_C,hm]
  by_cases he : i=k
  · subst k
    rw [ite_eq_left rfl,rootStage_eval_self,mul_assoc,←map_mul,
      inv_mul_cancel₀ (denomStage_nonzero i 28 (by omega)),map_one,mul_one]
  · rw [ite_eq_right he,rootStage_eval_other i.val 28 k.val k.isLt
      (by intro h; exact he (Fin.ext h.symm)),map_zero,mul_zero]

#print axioms rootStage_eval_self
#print axioms rootStage_eval_other
#print axioms qnodes_distinct
#print axioms interpolationTerm_eval
end I3
