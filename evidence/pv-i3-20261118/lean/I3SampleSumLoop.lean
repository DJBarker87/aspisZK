import I3SampleSumStep
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

/-- Generic source aggregation; the callback law must still be supplied by the fixed oracle readback. -/
theorem sample_sum_loop_polynomial {F : Type} (platform : I1.PlatformWord64)
    (inst : core.ops.function.FnMut F (Array aspis_core.field.QM31 10#usize)
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (round remaining : U32) (point pointOut : Array aspis_core.field.QM31 10#usize)
    (oracle oracleOut : F) (out : aspis_core.field.QM31)
    (Good : Array aspis_core.field.QM31 10#usize → F → Prop) (initialGood : Good point oracle)
    (term : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (hsize : (Usize.wrapping_shl 1#usize remaining).val ≤ 1024)
    (callback : ∀ current currentOracle assignment next nextOracle q,
      Good current currentOracle → assignment < Usize.wrapping_shl 1#usize remaining →
      host_sumcheck.set_suffix current round remaining assignment=ok next →
      inst.call_mut currentOracle next=ok (.Ok q,nextOracle) →
      Good next nextOracle ∧ CanonQM31 q ∧ absQM31 q=(term assignment.val).eval x)
    (success : host_sumcheck.sample_sum_loop inst point round oracle remaining aspis_core.field.QM31.ZERO 0#usize=
      ok (.Ok out,pointOut,oracleOut)) :
    Good pointOut oracleOut ∧ CanonQM31 out ∧ absQM31 out=(sampleSumPolynomial term (Usize.wrapping_shl 1#usize remaining).val).eval x := by
  apply I1.loop_return_invariant
    (fun state => host_sumcheck.sample_sum_loop.body inst round remaining state.1 state.2.1 state.2.2.1 state.2.2.2)
    (fun state => state.2.2.2.val ≤ (Usize.wrapping_shl 1#usize remaining).val ∧ Good state.1 state.2.1 ∧
      CanonQM31 state.2.2.1 ∧ absQM31 state.2.2.1=(sampleSumPolynomial term state.2.2.2.val).eval x)
    (fun result => match result.1 with
      | .Ok q => Good result.2.1 result.2.2 ∧ CanonQM31 q ∧ absQM31 q=(sampleSumPolynomial term (Usize.wrapping_shl 1#usize remaining).val).eval x
      | .Err _ => True)
    ?_ (point,oracle,aspis_core.field.QM31.ZERO,0#usize)
    ⟨by change 0 ≤ _; omega,initialGood,qm31_zero_canon,by simp [sampleSumPolynomial,absQM31_zero]⟩
    (.Ok out,pointOut,oracleOut) success
  rintro ⟨current,currentOracle,value,index⟩ ⟨hi,hgood,cv,ev⟩ flow hh
  dsimp only at hi hgood cv ev
  unfold host_sumcheck.sample_sum_loop.body at hh
  simp only [lift,bind_ok] at hh
  by_cases hlt : index < Usize.wrapping_shl 1#usize remaining
  · simp only [hlt,ite_true] at hh
    obtain ⟨next,hsuffix,hh⟩ := I1.bind_returns _ _ _ hh
    obtain ⟨⟨r,nextOracle⟩,hcall,hh⟩ := I1.bind_returns _ _ _ hh
    cases r with
    | Ok q =>
      simp only [Aeneas.Std.uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift] at hh
      obtain ⟨added,hadd,hh⟩ := I1.bind_returns _ _ _ hh
      cases Result.ok_injective hh
      obtain ⟨hg,cq,eq⟩ := callback current currentOracle index next nextOracle q hgood hlt hsuffix hcall
      obtain ⟨ca,ea⟩ := qm31_add_polynomial value q added cv cq (sampleSumPolynomial term index.val) (term index.val) x ev eq hadd
      have en : (Usize.wrapping_add index 1#usize).val=index.val+1 := by
        simpa only [show (1#usize).val=1 from rfl] using I2.wrap_add_small platform index 1#usize (by simp; omega)
      refine ⟨?_,hg,ca,?_⟩
      · change (Usize.wrapping_add index 1#usize).val ≤ _
        rw [en]
        have h : index.val < (Usize.wrapping_shl 1#usize remaining).val := hlt
        omega
      · change absQM31 added=(sampleSumPolynomial term (Usize.wrapping_add index 1#usize).val).eval x
        rw [en,sampleSumPolynomial_succ]
        exact ea
    | Err err =>
      simp only [Aeneas.Std.uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_eq,bind_ok] at hh
      cases Result.ok_injective hh
      trivial
  · simp only [hlt,ite_false] at hh
    cases Result.ok_injective hh
    have he : index.val=(Usize.wrapping_shl 1#usize remaining).val := by
      have hn : ¬index.val < (Usize.wrapping_shl 1#usize remaining).val := hlt
      omega
    exact ⟨hgood,cv,by simpa only [he] using ev⟩

#print axioms sample_sum_loop_polynomial
end I3
