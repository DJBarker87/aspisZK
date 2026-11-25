import I3PointClaimsNatural
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem host_oracle_calls
    {H T1 T2 : Type} (digest : aspis_core.digest.Digest32 H)
    (fn : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (commit : host_semantic.Commitments T2)
    (columns : QColumns) (self : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c : aspis_core.state_only_prefix.r0.Challenges) (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (point : Array aspis_core.field.QM31 10#usize)
    (out : aspis_core.field.QM31) (captureOut : host_semantic.build_with_helper_mode.closure_3 H T1 T2)
    (success : host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error.call_mut digest fn commit
      (columns,self,c,eta,coefficients) point=ok (.Ok out,captureOut)) :
    ∃ claims terminal c1 masks row g mask product subtotal a b extra,
      host_semantic.point_claims columns point=ok (.Ok claims) ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31 self claims point c=ok (.Ok terminal) ∧
      core.array.from_fn 16#usize (host_semantic.build_with_helper_mode.closure_3.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 digest fn commit) claims=ok c1 ∧
      core.array.from_fn 10#usize (host_semantic.build_with_helper_mode.closure_3.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 digest fn commit) claims=ok masks ∧
      Array.index_usize claims 0#usize=ok row ∧ Array.index_usize row 27#usize=ok g ∧
      aspis_core.state_only_hiding.state_only_selected_mask_value c1 masks g point=ok mask ∧
      aspis_core.field.QM31.mul eta terminal=ok product ∧
      aspis_core.field.QM31.add mask product=ok subtotal ∧
      Array.index_usize point 8#usize=ok a ∧ Array.index_usize point 9#usize=ok b ∧
      host_semantic.extra coefficients a b=ok extra ∧
      aspis_core.field.QM31.add subtotal extra=ok out ∧ captureOut=(columns,self,c,eta,coefficients) := by
  unfold host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6ArrayQM3110ResultQM31Error.call_mut at success
  simp only [uncurry_apply_pair] at success
  obtain ⟨r,hr,success⟩ := I1.bind_returns _ _ _ success
  cases r with
  | Err e => simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,Result.ok.injEq,Prod.mk.injEq,reduceCtorEq,false_and] at success
  | Ok claims =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at success
    obtain ⟨r1,hterm,success⟩ := I1.bind_returns _ _ _ success
    cases r1 with
    | Err e =>
      simp only [core.result.Result.map_err,host_semantic.build_with_helper_mode.closure_3.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame,Result.ok.injEq,Prod.mk.injEq,reduceCtorEq,false_and] at success
    | Ok terminal =>
      simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok] at success
      obtain ⟨c1,hc1,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨masks,hmasks,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨row,hrow,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨g,hg,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨mask,hmask,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨product,hproduct,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨subtotal,hsubtotal,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨extra,hextra,success⟩ := I1.bind_returns _ _ _ success
      obtain ⟨total,htotal,success⟩ := I1.bind_returns _ _ _ success
      have he := Result.ok_injective success
      have ev := core.result.Result.Ok.inj (congrArg Prod.fst he)
      have ec := congrArg Prod.snd he
      exact ⟨claims,terminal,c1,masks,row,g,mask,product,subtotal,a,b,extra,
        hr,hterm,hc1,hmasks,hrow,hg,hmask,hproduct,hsubtotal,ha,hb,hextra,
        by simpa only [ev] using htotal,ec.symm⟩

#print axioms host_oracle_calls
end I3
