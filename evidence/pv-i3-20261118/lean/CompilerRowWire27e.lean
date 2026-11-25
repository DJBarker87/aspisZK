import CompilerRowWire27d
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

/-- The helper closure of `build_with_material` (feature `r1p-check` build of the client of record): on a returned
`Ok`, the active-pole check `no_pole` passed and the emitted helper build returned the vector. -/
theorem material_helper_closure27 {H T1 : Type} (dg : aspis_core.digest.Digest32 H)
    (ci : host_semantic.Commitments T1)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (lam chi : aspis_core.field.QM31) (hv : alloc.vec.Vec aspis_core.field.QM31)
    (h : (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
      dg ci).call_once (compiled, pub) (lam, chi) = ok (core.result.Result.Ok hv)) :
    ∃ pv, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.transition pub = ok pv ∧
      aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
        compiled.trace pv.live_snapshot.next_pair_index lam chi = ok (core.result.Result.Ok hv) := by
  simp only [host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error,
    host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error.call_once]
    at h
  rename' h => h0
  have h := h0
  try dsimp only at h
  bn r hr
  tryc r val
  have hval : val = true := by
    cases val
    · exfalso; simp at h
    · rfl
  subst hval
  simp only [↓reduceIte] at h
  bn pv hpv
  bn r1 hr1
  have hr1' := map_err_ok_inv27 _ _ _ _ h
  rw [hr1'] at hr1
  exact ⟨pv, hpv, hr1⟩

/-- `build_with_material` returned `Ok`: the straight-line wiring of the emitted entry, ending in the equations the
copy branch consumes.  `hfrom` the merged-c1 construction, `hlen` its 26 columns of length 1024, `hpv` the public
statement's transition, `hcall` the helper build on the compiled trace at the live snapshot's pair index, `hs4`
the slice handed to the padding step has the helper vector's contents, `hap` the padding step returned success,
`hh1` the converted array has the padded slice's contents, `hsem` the `semantic_columns` call.  Adopted row:
`Vec::as_slice` (16 November). -/
theorem material_wire27 (platform : I1.PlatformWord64) (asSlice : StdVecAsSliceQM31Adopted16Nov)
    {H T1 : Type} (dg : aspis_core.digest.Digest32 H) (ci : host_semantic.Commitments T1)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d g h1_padding : Array aspis_core.field.QM31 1024#usize) (commitments : T1) (hash : H)
    (variant : transport.Variant) (built : host_semantic.BuiltSemantics H) (commitments' : T1)
    (h : host_semantic.build_with_material dg ci pub compiled noised mask_only d g h1_padding commitments hash variant
      = ok (core.result.Result.Ok built, commitments')) :
    ∃ (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
      (pv : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1)
      (hv : alloc.vec.Vec aspis_core.field.QM31) (s4 s6 : Slice aspis_core.field.QM31)
      (h1 : Array aspis_core.field.QM31 1024#usize),
      core.array.from_fn 26#usize
        (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg ci)
        (noised, mask_only) = ok c1 ∧
      (∀ i, i < 26 → (c1[i]!).val.length = 1024) ∧
      CanonQM31 built.challenges.lambda ∧ CanonQM31 built.challenges.chi ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.transition pub = ok pv ∧
      aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
        compiled.trace pv.live_snapshot.next_pair_index built.challenges.lambda built.challenges.chi
        = ok (core.result.Result.Ok hv) ∧
      s4.val = hv.val ∧
      aspis_prover.state_only_hiding.apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 (Array.to_slice h1_padding)
        = ok (core.result.Result.Ok (), s6) ∧
      h1.val = s6.val ∧
      host_semantic.semantic_columns c1 h1 g d = ok built.columns := by
  unfold host_semantic.build_with_material at h
  ba
  try dsimp only at h
  split at h
  · exfalso; simp at h
  ba
  try dsimp only at h
  split at h
  · exfalso; simp at h
  bn pv hpv
  bn b hb
  have hb' : b = false := by
    cases b
    · rfl
    · exfalso; simp at h
  subst hb'
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  bn c1 hfrom
  obtain ⟨hlen, hlam, hchi, hv, s4, s6, h1, hcall, hs4, hap, hh1, hsem⟩ := build_wire27 platform asSlice dg _ ci pub c1 d g h1_padding
    (compiled, pub) commitments hash variant built commitments' h
  obtain ⟨pv', hpv', hhelp⟩ := material_helper_closure27 dg ci compiled pub _ _ hv hcall
  have hpe : pv' = pv := Result.ok_injective (hpv'.symm.trans hpv)
  subst hpe
  exact ⟨c1, pv', hv, s4, s6, h1, hfrom, hlen, hlam, hchi, hpv, hhelp, hs4, hap, hh1, hsem⟩

#print axioms material_helper_closure27
#print axioms material_wire27

end I3
