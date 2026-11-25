import CompilerRowValueEntry22
import CompilerRowHelperSum34
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
open Classical

/-- DRAFT std row, NOT ADOPTED (the owner's items 14 / 23 cover integer widths only; to be put to the owner by the lead).
Projection form: whenever the emitted `Option<QM31>` equality returns a value, that value is the decision of equality of the
two options.  Argument-determined; reads no environment. -/
def StdOptionEqQM31 : Prop :=
  ∀ (a b : Option aspis_core.field.QM31) (r : Bool),
    core.option.Option.Insts.CoreCmpPartialEqOption.eq aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 a b = ok r →
      r = decide (a = b)

/-- Boolean outcome of the b1 test of `build_with_helper_mode` (`o != Some(ZERO)`), from the draft row alone: when the
helper sum is `Some ZERO`, any returned value of the test is `false` (the Err Public site does not fire). -/
theorem helper_sum_test_false35 (row : StdOptionEqQM31) (o : Option aspis_core.field.QM31)
    (ho : o = some aspis_core.field.QM31.ZERO) (b : Bool)
    (h : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31) o
      (some aspis_core.field.QM31.ZERO) = ok b) : b = false := by
  subst ho
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default at h
  simp only [core.option.Option.Insts.CoreCmpPartialEqOption] at h
  obtain ⟨r, hr, e⟩ := I1.bind_returns _ _ _ h
  have := row _ _ r hr
  simp only [this, decide_true, ok.injEq] at e
  simp [← e]

#print axioms helper_sum_test_false35
end I3
