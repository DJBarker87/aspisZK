import I3SampleSumLoop
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- Generic source aggregation; the callback law must still be supplied by the fixed oracle readback. -/
theorem sample_sum_polynomial {F : Type} (platform : I1.PlatformWord64)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (round : U32) (point pointOut : Array aspis_core.field.QM31 10#usize)
    (oracle oracleOut : F) (out : aspis_core.field.QM31)
    (Good : Array aspis_core.field.QM31 10#usize → F → Prop) (initialGood : Good point oracle)
    (term : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hsize : (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round)).val ≤ 1024)
    (callback : ∀ current currentOracle assignment next nextOracle q,
      Good current currentOracle → assignment < Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round) →
      host_sumcheck.set_suffix current round (U32.wrapping_sub 9#u32 round) assignment=ok next →
      inst.call_mut currentOracle next=ok (.Ok q,nextOracle) →
      Good next nextOracle ∧ CanonQM31 q ∧ absQM31 q=(term assignment.val).eval x)
    (success : host_sumcheck.sample_sum inst point round oracle=
      ok (.Ok out,pointOut,oracleOut)) :
    Good pointOut oracleOut ∧ CanonQM31 out ∧ absQM31 out=(sampleSumPolynomial term (Usize.wrapping_shl 1#usize (U32.wrapping_sub 9#u32 round)).val).eval x := by
  apply sample_sum_loop_polynomial platform inst round (U32.wrapping_sub 9#u32 round) point pointOut oracle oracleOut out Good initialGood term x hsize callback
  simpa only [host_sumcheck.sample_sum,lift,bind_ok] using success

#print axioms sample_sum_polynomial
end I3
