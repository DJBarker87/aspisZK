import PublicFields36c
import I3FeeBundlesS7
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

/-- A returned `Ok built` of the emitted `build_with_helper_mode` includes a returned `Ok` of `public_bytes pub`
(the `public_bytes` bind is the one `build_wire34` discards). -/
theorem build_public36 {H T1 T2 : Type} (dg : aspis_core.digest.Digest32 H)
    (fo : core.ops.function.FnOnce T1 (aspis_core.field.QM31 × aspis_core.field.QM31)
      (core.result.Result (alloc.vec.Vec aspis_core.field.QM31) r1_wire.Error))
    (ci : host_semantic.Commitments T2)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (d g h1_padding : Array aspis_core.field.QM31 1024#usize) (helper : T1) (commitments : T2) (hash : H)
    (variant : transport.Variant) (built : host_semantic.BuiltSemantics H) (commitments' : T2)
    (h : host_semantic.build_with_helper_mode dg fo ci pub c1 d g h1_padding helper commitments hash variant
      = ok (core.result.Result.Ok built, commitments')) :
    ∃ bytes, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub
      = ok (core.result.Result.Ok bytes) := by
  unfold host_semantic.build_with_helper_mode at h
  bn b hb
  have hb' : b = false := by
    cases b
    · rfl
    · exfalso; simp at h
  subst hb'
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  ba
  bt2 r hr v1
  bn r1 hr1
  bn r2 hr2
  tryc r2 v2
  have e := map_err_ok_inv27 _ _ _ _ hr2
  rw [e] at hr1
  exact ⟨v2, hr1⟩

/-- The same fact one layer up: `build_with_material` returning `Ok built`. -/
theorem material_public36 {H T1 : Type} (dg : aspis_core.digest.Digest32 H) (ci : host_semantic.Commitments T1)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d g h1_padding : Array aspis_core.field.QM31 1024#usize) (commitments : T1) (hash : H)
    (variant : transport.Variant) (built : host_semantic.BuiltSemantics H) (commitments' : T1)
    (h : host_semantic.build_with_material dg ci pub compiled noised mask_only d g h1_padding commitments hash variant
      = ok (core.result.Result.Ok built, commitments')) :
    ∃ bytes, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub
      = ok (core.result.Result.Ok bytes) := by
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
  exact build_public36 dg _ ci pub c1 d g h1_padding _ commitments hash variant built commitments' h


/-- A successful emitted `prove_masked_with_attempt` includes a returned `Ok` of `public_bytes pub`. -/
theorem entry_public_bytes36 {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant) (hash : H) (context : aspis_core.state_only_hiding.StateOnlyHidingContext)
    (binding : Array Std.U8 32#usize) (attempt : aspis_prover.state_only_entropy.StateOnlyAttemptSecrets)
    (nonce_store : T2) (check : C) (ns : T2) (ck : C)
    (pa : (alloc.vec.Vec Std.U8) × prover.MaskedFixtureAudit)
    (h : prover.prove_masked_with_attempt dg chk st pub compiled variant hash context binding attempt nonce_store check
      = ok (core.result.Result.Ok pa, ns, ck)) :
    ∃ bytes, aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.public_bytes pub
      = ok (core.result.Result.Ok bytes) := by
  unfold prover.prove_masked_with_attempt at h
  obtain ⟨⟨r, ns1⟩, hr, h⟩ := I1.bind_returns _ _ _ h
  bn r1 hr1
  tryc r1 val
  rcases val with ⟨reserved, material⟩
  have hrr := map_err_ok_inv27 _ _ _ _ hr1
  bn noised_c1 hcl
  obtain ⟨⟨r2, noised⟩, hap, h⟩ := I1.bind_returns _ _ _ h
  bn r3 hr3
  tryc r3 applied
  have hap' := map_err_ok_inv27 _ _ _ _ hr3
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
  exact material_public36 dg _ pub compiled noised applied.mask_only_c1 val4 g h1p _ hash variant val8 be' hbm

theorem entry_public_fields36 {H C T2 : Type} (dg : aspis_core.digest.Digest32 H) (chk : prover.AttemptCheck C)
    (st : aspis_prover.state_only_hiding.StateOnlyMaskNonceStore T2)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : aspis_statement.pool_v1.pair_forest_trace.PoolV1PairForestMergedC1CompilationV1)
    (variant : transport.Variant) (hash : H)
    (hran : AttemptRan28 dg chk st pub compiled variant hash)
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic pub = ok sp) :
    DigestPublicCanonicalS7 sp ∧ CanonM31 sp.asset_id ∧
      CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32) := by
  obtain ⟨a, ns1, ck1, pa, ns2, ck2, ctx, b, hrun⟩ := hran
  obtain ⟨bytes, hb⟩ := entry_public_bytes36 dg chk st pub compiled variant hash ctx b a ns1 ck1 ns2 ck2 pa hrun
  exact public_fields_canon36 pub sp hsp bytes hb

#print axioms entry_public_bytes36
#print axioms entry_public_fields36
end I3
