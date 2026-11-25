import I3SamplePolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem sample_sum_step_polynomial {F : Type}
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (round remaining : U32) (point point1 : Array aspis_core.field.QM31 10#usize)
    (oracle oracle1 : F) (value termValue added : aspis_core.field.QM31) (assignment : Usize)
    (cv : CanonQM31 value) (ct : CanonQM31 termValue)
    (term : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ev : absQM31 value=(sampleSumPolynomial term assignment.val).eval x)
    (et : absQM31 termValue=(term assignment.val).eval x)
    (hlt : assignment < Usize.wrapping_shl 1#usize remaining)
    (hsuffix : host_sumcheck.set_suffix point round remaining assignment=ok point1)
    (hcall : inst.call_mut oracle point1=ok (.Ok termValue,oracle1))
    (hadd : aspis_core.field.QM31.add value termValue=ok added) :
    host_sumcheck.sample_sum_loop.body inst round remaining point oracle value assignment=
      ok (.cont (point1,oracle1,added,Usize.wrapping_add assignment 1#usize)) ∧
    CanonQM31 added ∧ absQM31 added=(sampleSumPolynomial term (assignment.val+1)).eval x := by
  obtain ⟨ca,ea⟩ := qm31_add_polynomial value termValue added cv ct
    (sampleSumPolynomial term assignment.val) (term assignment.val) x ev et hadd
  refine ⟨?_,ca,?_⟩
  · simp only [host_sumcheck.sample_sum_loop.body,lift,bind_ok,hlt,ite_true,hsuffix,hcall,
      core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.uncurry,bind_ok,hadd]
  · rw [sampleSumPolynomial_succ]
    exact ea

#print axioms sample_sum_step_polynomial
end I3
