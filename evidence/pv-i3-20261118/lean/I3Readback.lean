import I2Successful12
namespace I3
open Aeneas Aeneas.Std Result ProverAspis

/-- The three points of one successful emitted point_claims call. This is a
readback lemma, not the Boolean-vertex or terminal cube-sum theorem. -/
theorem point_claims_readback
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (point : Array aspis_core.field.QM31 10#usize)
    (claims : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
    (success : host_semantic.point_claims columns point = ok (.Ok claims)) :
    ∃ points a b c va vb vc,
      r1_wire.statement_points point = ok points ∧
      Array.index_usize points 0#usize = ok a ∧
      host_semantic.lane_claims columns a = ok (.Ok va) ∧
      Array.index_usize points 1#usize = ok b ∧
      host_semantic.lane_claims columns b = ok (.Ok vb) ∧
      Array.index_usize points 2#usize = ok c ∧
      host_semantic.lane_claims columns c = ok (.Ok vc) ∧
      claims = Array.make 3#usize [va, vb, vc] := by
  unfold host_semantic.point_claims at success
  obtain ⟨points, hp, success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨a, ha, success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨ra, hra, success⟩ := I1.bind_returns _ _ _ success
  cases ra with
  | Err e => simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch,
      bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at success
  | Ok va =>
    simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at success
    obtain ⟨b, hb, success⟩ := I1.bind_returns _ _ _ success
    obtain ⟨rb, hrb, success⟩ := I1.bind_returns _ _ _ success
    cases rb with
    | Err e => simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at success
    | Ok vb =>
      simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at success
      obtain ⟨c, hc, success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨rc, hrc, success⟩ := I1.bind_returns _ _ _ success
      cases rc with
      | Err e => simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch,
          bind_ok, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, Result.ok.injEq, reduceCtorEq] at success
      | Ok vc =>
        simp only [bind_tc_eq, lift, core.result.Result.Insts.CoreOpsTry.branch,
          bind_ok, Result.ok.injEq, core.result.Result.Ok.injEq] at success
        exact ⟨points,a,b,c,va,vb,vc,hp,ha,hra,hb,hrb,hc,hrc,success.symm⟩

#print axioms point_claims_readback
end I3
