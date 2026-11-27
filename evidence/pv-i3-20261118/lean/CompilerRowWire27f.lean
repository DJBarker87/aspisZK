import CompilerRowWire27e
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000

/-- The emitted prove entry `prove_masked_with_attempt` returned `Ok`: the straight-line wiring of the copy branch's
per-execution equations (clone of the compiled merged c1, the mask application, the merged-c1 construction, the helper
build, the padding step, the converted array and the `semantic_columns` call), all about ONE execution. -/
theorem entry_wire27 (platform : I1.PlatformWord64) (asSlice : StdVecAsSliceQM31Adopted16Nov)
    {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant) (hash : H) (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (binding : Array Std.U8 32#usize) (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (nonce_store : T2) (check : C) (ns : T2) (ck : C)
    (pa : (alloc.vec.Vec Std.U8) × prover.MaskedFixtureAudit)
    (h : prover.prove_masked_with_attempt dg chk st pub compiled variant hash context binding attempt nonce_store check
      = ok (core.result.Result.Ok pa, ns, ck)) :
    ∃ (noised_c1 noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
      (material : StateOnlyMaskMaterial) (applied : AppliedStateOnlyMasks)
      (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
      (d g h1_padding : Array aspis_core.field.QM31 1024#usize)
      (pv : aspis_statement.pool_v1.pair_tree_profile.PoolV1PairLatePublicStatementV1)
      (built : host_semantic.BuiltSemantics H)
      (hv : alloc.vec.Vec aspis_core.field.QM31) (s4 s6 : Slice aspis_core.field.QM31)
      (h1 : Array aspis_core.field.QM31 1024#usize),
      aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone compiled.semantic_c1
        = ok noised_c1 ∧
      apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (core.result.Result.Ok applied, noised) ∧
      core.array.from_fn 26#usize
        (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg
          (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg))
        (noised, applied.mask_only_c1) = ok c1 ∧
      (∀ i, i < 26 → (c1[i]!).val.length = 1024) ∧
      CanonQM31 built.challenges.lambda ∧ CanonQM31 built.challenges.chi ∧
      aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.transition pub = ok pv ∧
      aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
        compiled.trace pv.live_snapshot.next_pair_index built.challenges.lambda built.challenges.chi
        = ok (core.result.Result.Ok hv) ∧
      s4.val = hv.val ∧
      apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 (Array.to_slice h1_padding)
        = ok (core.result.Result.Ok (), s6) ∧
      h1.val = s6.val ∧
      host_semantic.semantic_columns c1 h1 g d = ok built.columns := by
  unfold prover.prove_masked_with_attempt at h
  obtain ⟨⟨r, ns1⟩, hr, h⟩ := I1.bind_returns _ _ _ h
  bn r1 hr1
  tryc r1 val
  rcases val with ⟨reserved, material⟩
  bn noised_c1 hcl
  obtain ⟨⟨r2, noised⟩, hap, h⟩ := I1.bind_returns _ _ _ h
  bn r3 hr3
  tryc r3 applied
  have hap' := map_err_ok_inv27 _ _ _ _ hr3
  rw [hap'] at hap
  bn r4 hr4
  bn r5 hr5
  tryc r5 val2
  bn r6 hr6
  bn r7 hr7
  tryc r7 val3
  bn r8 hr8
  bn r9 hr9
  tryc r9 val4
  split at h
  · exfalso; simp at h
  split at h
  · exfalso; simp at h
  bn g hg
  bn h1p hh1p
  ba
  bn c1c hc1c
  ba
  bn moc hmoc
  ba
  ba
  bn b hb
  ba
  ba
  bn b1 hb1
  ba
  ba
  bn b2 hb2
  split at h
  · exfalso; simp at h
  split at h
  · exfalso; simp at h
  have eb : b = true := by cases b <;> first | rfl | (exfalso; simp at h)
  subst eb
  simp only [↓reduceIte] at h
  have eb1 : b1 = true := by cases b1 <;> first | rfl | (exfalso; simp at h)
  subst eb1
  simp only [↓reduceIte] at h
  have eb2 : b2 = true := by cases b2 <;> first | rfl | (exfalso; simp at h)
  subst eb2
  simp only [↓reduceIte] at h
  bn r10 hr10
  tryc r10 val5
  bn r11 hr11
  tryc r11 val6
  bn r12 hr12
  bn r13 hr13
  tryc r13 val7
  try dsimp only at h
  bn v hv
  obtain ⟨⟨r14, be'⟩, hbm, h⟩ := I1.bind_returns _ _ _ h
  bn r15 hr15
  tryc r15 val8
  have hr14 := map_err_ok_inv27 _ _ _ _ hr15
  rw [hr14] at hbm
  obtain ⟨c1, pv, hv, s4, s6, h1, hfrom, hlen, hlam, hchi, hpv, hhelp, hs4, hap2, hh1, hsem⟩ :=
    material_wire27 platform asSlice dg _ pub compiled noised applied.mask_only_c1 val4 g h1p _ hash variant val8 be' hbm
  exact ⟨noised_c1, noised, material, applied, c1, val4, g, h1p, pv, val8, hv, s4, s6, h1, hcl, hap, hfrom, hlen, hlam, hchi, hpv,
    hhelp, hs4, hap2, hh1, hsem⟩

#print axioms entry_wire27
end I3
