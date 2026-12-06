import AspisSemanticCarriedFields
import AspisRelationEquality
set_option autoImplicit false
noncomputable section
namespace AspisRefine.SemanticTranscript
open Aeneas Aeneas.Std AspisX1 aspis_r1_cost_probe
/-- The successful emitted continuation reaches the terminal and mask calls,
and its actual comparison equates running with the masked native terminal. -/
theorem verify_finish_arithmetic_source (H : Oracle) (pub : Semantic.EmittedPublic)
    (p : r1_wire.Prefix) (t : T) (challenges : aspis_core.state_only_prefix.r0.Challenges)
    (sem : r1_semantic.Verified Unit)
    (h : r1_semantic.verify_finish_unobserved (dig H) pub p t challenges=.ok (.Ok sem)) :
    ∃ running alpha t1 claims terminal a m row0 g mask vr extra etaT sum eg masked,
      r1_semantic.semantic_rounds (dig H) p t=.ok (.Ok (running,alpha,t1)) ∧
      r1_semantic.claims p=.ok (.Ok claims) ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
        pub claims alpha challenges=.ok (.Ok terminal) ∧
      core.array.from_fn 16#usize
        (r1_semantic.verify_finish_unobserved.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 (dig H)) claims=.ok a ∧
      core.array.from_fn 10#usize
        (r1_semantic.verify_finish_unobserved.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 (dig H)) claims=.ok m ∧
      Array.index_usize claims 0#usize=.ok row0 ∧ Array.index_usize row0 27#usize=.ok g ∧
      aspis_core.state_only_hiding.state_only_selected_mask_value a m g alpha=.ok mask ∧
      r1_wire.Prefix.validated_record p 25#u8=.ok (.Ok vr) ∧
      r1_wire.ValidatedRecord.decode_k 29#usize vr 87#usize=.ok (.Ok extra) ∧
      aspis_core.field.QM31.mul challenges.eta terminal=.ok etaT ∧
      aspis_core.field.QM31.add mask etaT=.ok sum ∧
      Array.index_usize extra 28#usize=.ok eg ∧
      aspis_core.field.QM31.add sum eg=.ok masked ∧ running=masked := by
  unfold r1_semantic.verify_finish_unobserved at h
  obtain ⟨r0,hs,h⟩ := Relation.bind_ok_inv _ _ _ h
  cases r0 with
  | Err e =>
    simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
  | Ok state1 =>
    try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
    rcases state1 with ⟨running,alpha,t1⟩
    try simp only [uncurry] at h
    obtain ⟨r1,hclaims,h⟩ := Relation.bind_ok_inv _ _ _ h
    cases r1 with
    | Err e =>
      simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
    | Ok claims =>
      try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
      obtain ⟨r2,hterminal,h⟩ := Relation.bind_ok_inv _ _ _ h
      obtain ⟨r3,hmap,h⟩ := Relation.bind_ok_inv _ _ _ h
      cases r3 with
      | Err e =>
        simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
      | Ok terminal =>
        have ht : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.terminal_qm31
            pub claims alpha challenges=.ok (.Ok terminal) := by
          cases r2 with
          | Err e => simp [core.result.Result.map_err,
              r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError,
              r1_semantic.verify_finish_unobserved.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once] at hmap
          | Ok v =>
            simp only [core.result.Result.map_err] at hmap
            have e := core.result.Result.Ok.inj (Result.ok_injective hmap)
            subst v
            exact hterminal
        try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
        obtain ⟨a,ha,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨a1,hm,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨a2,hr0,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨q,hg,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨mask,hmask,h⟩ := Relation.bind_ok_inv _ _ _ h
        obtain ⟨r4,hr4,h⟩ := Relation.bind_ok_inv _ _ _ h
        cases r4 with
        | Err e =>
          simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
        | Ok vr25 =>
          try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
          obtain ⟨r5,hextra,h⟩ := Relation.bind_ok_inv _ _ _ h
          cases r5 with
          | Err e =>
            simp [uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at h
          | Ok extra =>
            try simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,bind_ok] at h
            obtain ⟨q1,hmul,h⟩ := Relation.bind_ok_inv _ _ _ h
            obtain ⟨q2,hadd,h⟩ := Relation.bind_ok_inv _ _ _ h
            obtain ⟨q3,heidx,h⟩ := Relation.bind_ok_inv _ _ _ h
            obtain ⟨masked,hmasked,h⟩ := Relation.bind_ok_inv _ _ _ h
            obtain ⟨b,hne,h⟩ := Relation.bind_ok_inv _ _ _ h
            split at h
            · have he := Result.ok_injective h
              cases he
            ·
              rename_i hb
              have eb : b=false := by
                cases b with
                | false => rfl
                | true => exact False.elim (hb rfl)
              rw [eb] at hne
              have eqn : running=masked := by
                classical
                by_contra he
                simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
                  Relation.qm31_eq_returns,he] at hne
              exact ⟨running,alpha,t1,claims,terminal,a,a1,a2,q,mask,vr25,extra,q1,q2,q3,masked,
                hs,hclaims,ht,ha,hm,hr0,hg,hmask,hr4,hextra,hmul,hadd,heidx,hmasked,eqn⟩

#print axioms verify_finish_arithmetic_source
end AspisRefine.SemanticTranscript
end
