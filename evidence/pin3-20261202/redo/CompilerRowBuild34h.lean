import CompilerRowWire27d
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem build_wire34 (platform : I1.PlatformWord64) (asSlice : StdVecAsSliceQM31Adopted16Nov)
    {H T1 T2 : Type} (dg : aspis_core.digest.Digest32 H)
    (fo : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (ci : host_semantic.Commitments T2)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d g h1_padding : Array aspis_core.field.QM31 1024#usize) (helper : T1) (commitments : T2) (hash : H)
    (variant : transport.Variant) (built : host_semantic.BuiltSemantics H) (commitments' : T2)
    (h : host_semantic.build_with_helper_mode dg fo ci pub c1 d g h1_padding helper commitments hash variant
      = ok (core.result.Result.Ok built, commitments')) :
    (∀ i, i < 26 → (c1[i]!).val.length = 1024) ∧
    CanonQM31 built.challenges.lambda ∧ CanonQM31 built.challenges.chi ∧
    ∃ (hv : alloc.vec.Vec aspis_core.field.QM31) (s4 s6 : Slice aspis_core.field.QM31)
      (h1 : Array aspis_core.field.QM31 1024#usize),
      fo.call_once helper (built.challenges.lambda, built.challenges.chi) = ok (core.result.Result.Ok hv) ∧
      s4.val = hv.val ∧
      aspis_prover.state_only_hiding.apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 (Array.to_slice h1_padding)
        = ok (core.result.Result.Ok (), s6) ∧
      h1.val = s6.val ∧
      host_semantic.semantic_columns c1 h1 g d = ok built.columns ∧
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
        tr out s2 built.columns (pub, built.challenges, built.challenges.eta, dc) = ok (.Ok (pF, rF), tF, oF) := by
  unfold host_semantic.build_with_helper_mode at h
  bn b hb
  have hb' : b = false := by
    cases b
    · rfl
    · exfalso; simp at h
  subst hb'
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hlen := noncanonical_inputs_len27 platform c1 d g hb
  ba
  bt2 r hr v1
  ba
  bt r2 hr2 v2
  bt r3 hr3 v3
  ba
  ba
  ba
  bt3 r4 hr4 lam
  ba
  bt3 r5 hr5 chi
  bn r6 hr6
  tryc r6 hv
  obtain ⟨⟨s4, back⟩, hps, h⟩ := I1.bind_returns _ _ _ h
  bn s5 hs5
  obtain ⟨⟨r7, s6⟩, hr7, h⟩ := I1.bind_returns _ _ _ h
  bn r8 hr8
  tryc r8 u
  bn s7 hs7
  bn r9 hr9
  bn r10 hr10
  tryc r10 val9
  ba
  ba
  bn b1 hb1
  have hb1' : b1 = false := by
    cases b1
    · rfl
    · exfalso; simp at h
  subst hb1'
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  try dsimp only at h
  bt2 r11 hr11 val10
  ba
  bt3 r12 hr12 val12
  ba
  bt3 r13 hr13 v13
  ba
  bt3 r14 hr14 v14
  ba
  bt3 r15 hr15 v15
  ba
  bt3 r16 hr16 v16
  ba
  bt3 r17 hr17 v17
  ba
  bt3 r18 hr18 v18
  ba
  bt3 r19 hr19 v19
  ba
  bt3 r20 hr20 v20
  ba
  bt3 r21 hr21 v21
  ba
  bt3 r22 hr22 v22
  ba
  bt3 r23 hr23 v23
  bn cols hcols
  bn dc hdc
  bn ms hms
  bn q0 hq0
  bn q1 hq1
  bn s1 hs1
  bn q2 hq2
  bn q3 hq3
  bn s2 hs2
  ba
  ba
  ba
  obtain ⟨⟨r24, bytes15, tr35⟩, hr24, h⟩ := I1.bind_returns _ _ _ h
  tryc r24 v24
  obtain ⟨⟨r25, tr37, bytes16⟩, hr25, h⟩ := I1.bind_returns _ _ _ h
  tryc r25 val38
  rcases val38 with ⟨alpha, rr⟩
  bt r26 hr26 val39
  ba
  ba
  ba
  ba
  ba
  ba
  ba
  bt r27 hr27 val40
  bt2 r28 hr28 val42
  ba
  ba
  ba
  ba
  bt r29 hr29 val43
  bt2 r30 hr30 val45
  ba
  bn b2 hb2
  have hb2' : b2 = false := by
    cases b2
    · rfl
    · exfalso; simp at h
  subst hb2'
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have e := Result.ok_injective h
  have e1 := (Prod.mk.inj e).1
  have e2 := core.result.Result.Ok.inj e1
  subst e2
  have hps' := Result.ok_injective hps
  have h4 : s4 = hv.slice := (congrArg Prod.fst hps').symm
  have hback : back = fun s => ({ slice := s } : alloc.vec.Vec aspis_core.field.QM31) := (congrArg Prod.snd hps').symm
  have hs5' := Result.ok_injective hs5
  have hr7' := map_err_ok_inv27 _ _ _ _ hr8
  have hr9' := map_err_ok_inv27 _ _ _ _ hr10
  rw [hr9'] at hr9
  have hv9 := try_from_ok_inv27 _ _ _ hr9
  obtain ⟨s', hs'a, hs'b⟩ := asSlice (back s6)
  have hs7e : s7 = s' := Result.ok_injective (hs7.symm.trans hs'a)
  subst hs7e
  have hz : ∀ q ∈ [v13, v14, v15, v16, v17, v18, v19, v20, v21, v22], CanonQM31 q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr13
    · exact semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr14
    · exact semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr15
    · exact semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr16
    · exact semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr17
    · exact semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr18
    · exact semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr19
    · exact semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr20
    · exact semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr21
    · exact semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr22
  refine ⟨hlen, semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr4, semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr5,
    hv, s4, s6, val9, hr6, ?_, ?_, ?_, hcols, semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr12,
    semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr23, semantic_scalar_canon27 _ _ _ _ _ _ _ _ hr24, hz,
    dc, ms, q0, q1, q2, q3, s1, s2, tr35, bytes15, alpha, rr, tr37, bytes16, hdc, hms, hq0, hq1, hs1, hq2, hq3, hs2, hr25⟩
  · rw [h4]; rfl
  · rw [hr7'] at hr7
    cases u
    have e5 : s5 = Array.to_slice h1_padding := hs5'.symm
    subst e5
    exact hr7
  · rw [hv9, hs'b, hback]
    rfl

#print axioms build_wire34
end I3
