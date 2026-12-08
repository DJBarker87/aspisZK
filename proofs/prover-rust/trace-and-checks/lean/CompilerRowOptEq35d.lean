import CompilerRowValueEntry22
import CompilerRowHelperSum34
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
open Classical

/-- Plain match outcome of the `h1_zero` test of `build_with_helper_mode`:
when the helper sum is `some ZERO`, the match returns `ok true`. -/
theorem helper_sum_test_true35 (o : Option aspis_core.field.QM31)
    (ho : o = some aspis_core.field.QM31.ZERO) (b : Bool)
    (h : (match (generalizing := false) o with
      | none => ok false
      | some sum => aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq sum aspis_core.field.QM31.ZERO) = ok b) :
    b = true := by
  subst ho
  dsimp only at h
  have hz : aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
      aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO = ok true := by
    simp only [aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq,
      aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq,
      aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,
      bind_tc_eq, bind_ok, decide_true, ↓reduceIte]
  rw [hz] at h
  exact (Result.ok_injective h).symm

#print axioms helper_sum_test_true35
end I3
