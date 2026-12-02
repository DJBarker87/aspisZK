import I3SliceArrayLength
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem composition_parts_calls
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (claims : Array aspis_core.field.QM31 84#usize) (point : Array aspis_core.field.QM31 10#usize)
    (lambda chi theta comp g h1 active : aspis_core.field.QM31)
    (c1 : Array aspis_core.field.QM31 16#usize) (mask : Array aspis_core.field.QM31 10#usize)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts sp claims point lambda chi theta=
      ok (.Ok (comp,c1,mask,g,h1,active))) :
    ∃ a a1 a2 maskOnly selectors sops poseidon semantic helper variant copy prepared middle final gg,
      core.array.from_fn 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=ok a ∧
      core.array.from_fn 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=ok a1 ∧
      core.array.from_fn 16#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=ok a2 ∧
      core.array.from_fn 10#usize aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 claims=ok maskOnly ∧
      aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.boxed_at_point point=ok selectors ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.poseidon_selectors selectors=ok sops ∧
      aspis_statement.state_only_poseidon.evaluate_state_only_poseidon_oracle_projected {z:=a,succ_z:=a1,xor12_z:=a2} sops=ok poseidon ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.semantic_packed sp {z:=a,succ_z:=a1,xor12_z:=a2} selectors=ok semantic ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim claims 0#usize 26#usize=ok helper ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.copy_variant sp.variant=ok variant ∧
      aspis_statement.pool_v1.pair_forest_copy_terminal.evaluate_with_selectors a helper selectors lambda chi sp.transition.live_snapshot.next_pair_index variant=ok copy ∧
      aspis_core.field.PreparedQm31Multiplier.new theta=ok prepared ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0 semantic prepared copy.residual 24#usize=ok middle ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1 poseidon prepared middle 4#usize=ok final ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.selected_claim claims 0#usize 27#usize=ok gg ∧
      (comp,c1,mask,g,h1,active)=(final,a,maskOnly,gg,helper,copy.active) := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts at success
  obtain ⟨invalid,hinvalid,success⟩ := I1.bind_returns _ _ _ success
  cases invalid with
  | true => simp only [if_true,Result.ok.injEq,reduceCtorEq] at success
  | false =>
    simp only [Bool.false_eq_true,ite_false] at success
    obtain ⟨limit,hlimit,success⟩ := I1.bind_returns _ _ _ success
    split at success
    · simp only [Result.ok.injEq,reduceCtorEq] at success
    · obtain ⟨feeResult,hfee,success⟩ := I1.bind_returns _ _ _ success
      cases feeResult with
      | Err e => simp only [Result.ok.injEq,reduceCtorEq] at success
      | Ok unit =>
        obtain ⟨r,hr,success⟩ := I1.bind_returns _ _ _ success
        cases r with
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame,Result.ok.injEq,reduceCtorEq] at success
        | Ok value =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,bind_ok,lift,
            selected_h1_column,selected_g_column,slice_array_length] at success
          obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨a1,ha1,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨a2,ha2,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨maskOnly,hm,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨selectors,hs,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨sops,hso,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨poseidon,hp,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨semantic,hsem,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨helper,hh,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨variant,hv,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨copy,hcopy,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨prepared,hprep,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨middle,hmid,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨final,hfin,success⟩ := I1.bind_returns _ _ _ success
          obtain ⟨gg,hg,success⟩ := I1.bind_returns _ _ _ success
          exact ⟨a,a1,a2,maskOnly,selectors,sops,poseidon,semantic,helper,variant,copy,prepared,middle,final,gg,
            ha,ha1,ha2,hm,hs,hso,hp,hsem,hh,hv,hcopy,hprep,hmid,hfin,hg,
            (core.result.Result.Ok.inj (Result.ok_injective success)).symm⟩

#print axioms composition_parts_calls
end I3
