import CompilerRowPadCanon33d
import CompilerRowBuild34h
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem ite_err_ok_inv {α β γ E : Type} (cond : Bool) (e : E) (b1 : β) (c1 : γ)
    (k : Result (core.result.Result α E × β × γ)) (a : α) (b2 : β) (c2 : γ)
    (h : (if cond then ok (core.result.Result.Err e, b1, c1) else k) = ok (core.result.Result.Ok a, b2, c2)) :
    k = ok (core.result.Result.Ok a, b2, c2) := by
  cases cond
  · exact h
  · exfalso; have h0 := (Prod.mk.inj (Result.ok_injective h)).1; cases h0

private theorem ite_ok_err_inv {α β γ E : Type} (cond : Bool) (e : E) (b1 : β) (c1 : γ)
    (k : Result (core.result.Result α E × β × γ)) (a : α) (b2 : β) (c2 : γ)
    (h : (if cond then k else ok (core.result.Result.Err e, b1, c1)) = ok (core.result.Result.Ok a, b2, c2)) :
    k = ok (core.result.Result.Ok a, b2, c2) := by
  cases cond
  · exfalso; have h0 := (Prod.mk.inj (Result.ok_injective h)).1; cases h0
  · exact h

/-- The build-side facts of the emitted `build_with_helper_mode` that the `prove_sumcheck` call consumes (read from its
`Ok` return): canonical `theta`, `mu`, `eta`, `zc`, the coefficient array `dc`, the initial-claim equations, and the
`prove_sumcheck` call itself returning `Ok`, all on `built.columns` and `built.challenges`. -/
def BuildExtra34 {H T1 T2 : Type} (dg : aspis_core.digest.Digest32 H)
    (fo : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (ci : host_semantic.Commitments T2)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public) (variant : transport.Variant)
    (d : Array aspis_core.field.QM31 1024#usize) (built : host_semantic.BuiltSemantics H) : Prop :=
CanonQM31 built.challenges.theta ∧ CanonQM31 built.challenges.mu ∧ CanonQM31 built.challenges.eta ∧
    (∀ q ∈ built.challenges.zc.val, CanonQM31 q) ∧
    ∃ (dc : Array aspis_core.field.QM31 1024#usize) (total q0 q1 q2 q3 s1 s2 : aspis_core.field.QM31)
      (tr : r1_wire.SemanticTranscript H) (out : alloc.vec.Vec U8)
      (pF : Array aspis_core.field.QM31 10#usize) (rF : aspis_core.field.QM31)
      (tF : r1_wire.SemanticTranscript H) (oF : alloc.vec.Vec U8),
      transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy variant d = ok dc ∧
      host_semantic.rows_mask_sum built.columns = ok total ∧
      host_semantic.side_fold dc 0#usize = ok q0 ∧
      aspis_core.field.QM31.mul_m31 q0 512#u32 = ok q1 ∧
      aspis_core.field.QM31.add total q1 = ok s1 ∧
      host_semantic.side_fold dc 1#usize = ok q2 ∧
      aspis_core.field.QM31.mul_m31 q2 512#u32 = ok q3 ∧
      aspis_core.field.QM31.add s1 q3 = ok s2 ∧
      host_sumcheck.prove_sumcheck_folded dg
        (host_semantic.build_with_helper_mode.closure_3.Insts.CoreOpsFunctionFnMutPairShared5ArrayArrayQM31293Shared6ArrayQM3110ResultQM31Error dg fo ci)
        tr out s2 built.columns (pub, built.challenges, built.challenges.eta, dc) = ok (.Ok (pF, rF), tF, oF)

theorem material_wire34 (platform : I1.PlatformWord64)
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
      host_semantic.semantic_columns c1 h1 g d = ok built.columns ∧
      BuildExtra34 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg ci) ci pub variant d built := by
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
  obtain ⟨hlen, hlam, hchi, hv, s4, s6, h1, hcall, hs4, hap, hh1, hsem, hextra⟩ := build_wire34 platform dg _ ci pub c1 d g h1_padding
    (compiled, pub) commitments hash variant built commitments' h
  obtain ⟨pv', hpv', hhelp⟩ := material_helper_closure27 dg ci compiled pub _ _ hv hcall
  have hpe : pv' = pv := Result.ok_injective (hpv'.symm.trans hpv)
  subst hpe
  exact ⟨c1, pv', hv, s4, s6, h1, hfrom, hlen, hlam, hchi, hpv, hhelp, hs4, hap, hh1, hsem, hextra⟩


/-- `entry_wire27` (same statement, same proof) with the one added conjunct: the padding array `h1_padding` of the
SAME execution has canonical entries.  The added hypothesis is the DRAFT std row `StdMemTakeVecQM31ReturnsOld`
(23 November 2026, not adopted). -/
theorem entry_wire34 (platform : I1.PlatformWord64) (takeRow : StdMemTakeVecQM31ReturnsOld)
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
      host_semantic.semantic_columns c1 h1 g d = ok built.columns ∧
      (∀ r, r < 1024 → CanonQM31 h1_padding.val[r]!) ∧
      BuildExtra34 dg (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error dg (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg))
        (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments dg) pub variant d built := by
  unfold prover.prove_masked_with_attempt at h
  obtain ⟨⟨r, ns1⟩, hr, h⟩ := I1.bind_returns _ _ _ h
  bn r1 hr1
  tryc r1 val
  rcases val with ⟨reserved, material⟩
  have hrr := map_err_ok_inv27 _ _ _ _ hr1
  rw [hrr] at hr
  have hmat := reserve_build_canon33 platform _ _ _ _ _ _ _ _ _ _ hr
  bn noised_c1 hcl
  obtain ⟨⟨r2, noised⟩, hap, h⟩ := I1.bind_returns _ _ _ h
  bn r3 hr3
  tryc r3 applied
  have hap' := map_err_ok_inv27 _ _ _ _ hr3
  rw [hap'] at hap
  have happ := apply_h1_33 platform takeRow _ _ _ _ hap
  bn r4 hr4
  bn r5 hr5
  tryc r5 val2
  bn r6 hr6
  bn r7 hr7
  tryc r7 val3
  have h := ite_err_ok_inv _ _ _ _ _ _ _ _ h
  bn val4 hval4
  have h := ite_err_ok_inv _ _ _ _ _ _ _ _ h
  have h := ite_err_ok_inv _ _ _ _ _ _ _ _ h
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
  have h := ite_err_ok_inv _ _ _ _ _ _ _ _ h
  have h := ite_err_ok_inv _ _ _ _ _ _ _ _ h
  have h := ite_ok_err_inv _ _ _ _ _ _ _ _ h
  have h := ite_ok_err_inv _ _ _ _ _ _ _ _ h
  have h := ite_ok_err_inv _ _ _ _ _ _ _ _ h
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
  obtain ⟨c1, pv, hv, s4, s6, h1, hfrom, hlen, hlam, hchi, hpv, hhelp, hs4, hap2, hh1, hsem, hextra⟩ :=
    material_wire34 platform dg _ pub compiled noised applied.mask_only_c1 val4 g h1p _ hash variant val8 be' hbm
  have hpc := from_fn_padding_canon33 dg chk st _ h1p (by rw [happ]; exact hmat) hh1p
  exact ⟨noised_c1, noised, material, applied, c1, val4, g, h1p, pv, val8, hv, s4, s6, h1, hcl, hap, hfrom, hlen, hlam, hchi, hpv,
    hhelp, hs4, hap2, hh1, hsem, hpc, hextra⟩

#print axioms material_wire34
#print axioms entry_wire34
end I3
