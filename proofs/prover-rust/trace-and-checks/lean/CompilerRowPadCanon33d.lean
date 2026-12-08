import CompilerRowPadCanon33c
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
set_option maxHeartbeats 1000000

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

/-- The emitted reserve-and-build entry returning `Ok (reserved, material)`: the padding vector of `material` is
canonical. -/
theorem reserve_build_canon33 {H T1 : Type} (platform : I1.PlatformWord64)
    (dg : aspis_core.digest.Digest32 H) (store : StateOnlyMaskNonceStore T1)
    (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets) (hash : H)
    (binding : Array U8 32#usize) (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (ns0 : T1) (reserved : aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets)
    (material : StateOnlyMaskMaterial) (ns : T1)
    (h : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
      dg store attempt hash binding context ns0 = ok (core.result.Result.Ok (reserved, material), ns)) :
    ∀ x ∈ material.h1_padding.val, CanonQM31 x := by
  unfold aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest at h
  obtain ⟨bne, hbne, h⟩ := I1.bind_returns _ _ _ h
  split at h
  · have e := Result.ok_injective h
    have e1 := (Prod.mk.inj e).1
    cases e1
  · split at h
    · have e := Result.ok_injective h
      have e1 := (Prod.mk.inj e).1
      cases e1
    · split at h
      · have e := Result.ok_injective h
        have e1 := (Prod.mk.inj e).1
        cases e1
      · obtain ⟨⟨b1, ns1⟩, hres, h⟩ := I1.bind_returns _ _ _ h
        change (if b1 = true then _ else _) = _ at h
        split at h
        · obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨⟨r, pre⟩, hr, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
          rcases r with val | err
          · simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            have e2 := Result.ok_injective hcf
            subst e2
            dsimp only at h
            split at h
            · obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
              have e := Result.ok_injective h
              have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
              have e3 := (Prod.mk.inj e1).2
              subst e3
              exact material_entropy_canon33 platform _ _ _ _ _ _ _ _ _ hr
            · have e := Result.ok_injective h
              have e1 := (Prod.mk.inj e).1
              cases e1
          · exfalso
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            have e2 := Result.ok_injective hcf
            subst e2
            simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame, bind_ok, bind_tc_ok] at h
            have e := Result.ok_injective h
            have e1 := (Prod.mk.inj e).1
            simp at e1
        · have e := Result.ok_injective h
          have e1 := (Prod.mk.inj e).1
          cases e1

/-- The converted padding array of `prove_masked_with_attempt` (`from_fn` over the padding vector) has canonical
entries when the vector has. -/
theorem from_fn_padding_canon33 {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (v : alloc.vec.Vec aspis_core.field.QM31) (h1p : Array aspis_core.field.QM31 1024#usize)
    (hv : ∀ x ∈ v.val, CanonQM31 x)
    (h : core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31 dg chk st) v = ok h1p) :
    ∀ r, r < 1024 → CanonQM31 h1p.val[r]! := by
  have hm : ∀ x ∈ h1p.val, CanonQM31 x := by
    refine I1.std_from_fn_preserves _ _ _ _ CanonQM31 (fun c : alloc.vec.Vec aspis_core.field.QM31 => ∀ x ∈ c.val, CanonQM31 x)
      v h1p hv ?_ h
    intro c i x c' hc hh
    simp only [prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31,
      prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut] at hh
    obtain ⟨q, hq, hh⟩ := I1.bind_returns _ _ _ hh
    have e := Result.ok_injective hh
    have e1 := Prod.mk.inj e
    obtain ⟨e2, e3⟩ := e1
    subst e2 e3
    exact ⟨I1.vec_index_preserves _ _ _ _ hc hq, hc⟩
  intro r hr
  have hlen : h1p.val.length = 1024 := by rw [Array.length_eq]; simp
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  exact hm _ (List.getElem_mem _)

/-- `entry_wire27` (same statement, same proof) with the one added conjunct: the padding array `h1_padding` of the
SAME execution has canonical entries.  The added hypothesis is the DRAFT std row `StdMemTakeVecQM31ReturnsOld`
(23 November 2026, not adopted). -/
theorem entry_wire33 (platform : I1.PlatformWord64) (takeRow : StdMemTakeVecQM31ReturnsOld)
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
      (∀ r, r < 1024 → CanonQM31 h1_padding.val[r]!) := by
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
  obtain ⟨c1, pv, hv, s4, s6, h1, hfrom, hlen, hlam, hchi, hpv, hhelp, hs4, hap2, hh1, hsem⟩ :=
    material_wire27 platform dg _ pub compiled noised applied.mask_only_c1 val4 g h1p _ hash variant val8 be' hbm
  have hpc := from_fn_padding_canon33 dg chk st _ h1p (by rw [happ]; exact hmat) hh1p
  exact ⟨noised_c1, noised, material, applied, c1, val4, g, h1p, pv, val8, hv, s4, s6, h1, hcl, hap, hfrom, hlen, hlam, hchi, hpv,
    hhelp, hs4, hap2, hh1, hsem, hpc⟩

#print axioms reserve_build_canon33
#print axioms from_fn_padding_canon33
#print axioms entry_wire33
end I3
