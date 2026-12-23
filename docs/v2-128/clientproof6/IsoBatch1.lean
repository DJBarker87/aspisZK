import IsoEngine

noncomputable section
open Lean Elab Command Aeneas Aeneas.Std Result V2.ClientProof.Iso V2.ClientProof.Iso.Engine

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Phase 1a: prep functions and `sample_mask_h1_padding_row` (needed by the single `partial_fixpoint`)
run_cmd liftTermElabM do
  let roots := [
    ``AspisV2Client.f5w24_prover.SharedLoPoints.new,
    ``AspisV2Client.f5w24_prover.ProverSessionC1.start_attempt_loop,
    ``AspisV2Client.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24,
    ``AspisV2Client.f5w24_prover.derive_balanced_d,
    ``AspisV2Client.f5w24_prover.derive_balanced_h_padding,
    ``AspisV2Client.aspis_prover.state_only_hiding.sample_mask_h1_padding_row,
    ``AspisV2Client.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS
  ]
  let mut st : IsoState := {}
  for r in roots do
    let (thm, st') ← (proveDecl r).run st
    st := st'
    logInfo m!"OK {thm} (total={st.proved.toList.length}, indRels={st.indRels.toList.length})"

-- Phase 1b: the unique `partial_fixpoint` function in the entire prover crate
namespace V2.ClientProof.Iso.GenThm

private theorem usize_numBits_gt_10 : 10 < UScalarTy.Usize.numBits := by
  have h := System.Platform.numBits_eq
  change 10 < System.Platform.numBits
  rcases h with h | h <;> omega

private theorem usize_two_pow_gt_1024 : 1024 < 2 ^ UScalarTy.Usize.numBits := by
  have h := System.Platform.numBits_eq
  change 1024 < 2 ^ System.Platform.numBits
  rcases h with h | h <;> rw [h] <;> decide

private theorem state_only_poseidon_trace_rows_client :
    _root_.AspisV2Client.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = ok 1024#usize := by
  unfold _root_.AspisV2Client.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS
  change UScalar.shiftLeft_IScalar 1#usize 10#i32 = ok 1024#usize
  unfold UScalar.shiftLeft_IScalar
  have hc1 : (0 : Int) ≤ (10#i32).val := by decide
  simp only [hc1, ↓reduceIte]
  unfold UScalar.shiftLeft
  have h10 : (10#i32).toNat = 10 := by decide
  rw [h10]
  have hlt : 10 < UScalarTy.Usize.numBits := usize_numBits_gt_10
  simp only [hlt, ↓reduceIte]
  congr 1
  apply UScalar.eq_of_val_eq
  have h1 : (1#usize).val = 1 := rfl
  have h1024 : (1024#usize).val = 1024 := rfl
  change ((1#usize).bv <<< 10).toNat = (1024#usize).val
  rw [BitVec.toNat_shiftLeft, h1024]
  change (1#usize).val <<< 10 % 2 ^ UScalarTy.Usize.numBits = 1024
  rw [h1]
  exact Nat.mod_eq_of_lt usize_two_pow_gt_1024

private theorem state_only_poseidon_trace_rows_prover (agree : ClientProverAgreement) :
    _root_.AspisV2Prover.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS = ok 1024#usize := by
  have h := GenThm.AspisV2Client.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS agree
  rw [state_only_poseidon_trace_rows_client] at h
  cases hp : _root_.AspisV2Prover.aspis_statement.state_only_poseidon.STATE_ONLY_POSEIDON_TRACE_ROWS with
  | ret v =>
    rw [hp] at h
    simp only [RelResult, Result.match.ok] at h
    subst h; rfl
  | div => rw [hp] at h; simp [RelResult, Result.match.ok, Result.match.div] at h
  | vis e k => rw [hp] at h; simp [RelResult, Result.match.ok, Result.match.vis] at h

private theorem sample_mask_h1_padding_from_aux
    (agree : ClientProverAgreement)
    (H1 H2 : Type) (RH : H1 → H2 → Prop)
    (d1 : _root_.AspisV2Client.aspis_core.digest.Digest32 H1)
    (d2 : _root_.AspisV2Prover.aspis_core.digest.Digest32 H2)
    (hd : GenRel.AspisV2Client.aspis_core.digest.Digest32 H1 H2 RH d1 d2)
    (a1 a2 : Std.Array Bool 1024#usize) (ha : RelArray Eq a1 a2)
    (dep : Usize) :
    ∀ (k : Nat) (row : Usize)
      (e1 : _root_.AspisV2Client.aspis_prover.state_only_hiding.SeedExpander H1)
      (e2 : _root_.AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander H2)
      (_ : GenRel.AspisV2Client.aspis_prover.state_only_hiding.SeedExpander H1 H2 RH e1 e2)
      (v1 : alloc.vec.Vec _root_.AspisV2Client.aspis_core.field.QM31)
      (v2 : alloc.vec.Vec _root_.AspisV2Prover.aspis_core.field.QM31)
      (_ : RelVec GenRel.AspisV2Client.aspis_core.field.QM31 v1 v2),
      1024 - row.val ≤ k →
      RelResult
        (RelProd
          (RelCoreResult (RelVec GenRel.AspisV2Client.aspis_core.field.QM31)
            GenRel.AspisV2Client.aspis_prover.state_only_hiding.StateOnlyMaskBuildError)
          (GenRel.AspisV2Client.aspis_prover.state_only_hiding.SeedExpander H1 H2 RH))
        (_root_.AspisV2Client.aspis_prover.state_only_hiding.sample_mask_h1_padding_from d1 e1 v1 row a1 dep)
        (_root_.AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding_from d2 e2 v2 row a2 dep)
  | 0, row, e1, e2, he, v1, v2, hv, hk => by
    rw [_root_.AspisV2Client.aspis_prover.state_only_hiding.sample_mask_h1_padding_from.eq_1,
        _root_.AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding_from.eq_1,
        state_only_poseidon_trace_rows_client, state_only_poseidon_trace_rows_prover agree,
        bind_ok, bind_ok]
    have hge : row ≥ 1024#usize := by
      change 1024 ≤ row.val
      omega
    simp only [hge, ↓reduceIte]
    exact relResult_ok ⟨hv, he⟩
  | k + 1, row, e1, e2, he, v1, v2, hv, hk => by
    rw [_root_.AspisV2Client.aspis_prover.state_only_hiding.sample_mask_h1_padding_from.eq_1,
        _root_.AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding_from.eq_1,
        state_only_poseidon_trace_rows_client, state_only_poseidon_trace_rows_prover agree,
        bind_ok, bind_ok]
    by_cases hge : row ≥ 1024#usize
    · simp only [hge, ↓reduceIte]
      exact relResult_ok ⟨hv, he⟩
    · simp only [hge, ↓reduceIte]
      have hlt : row.val < 1024 := by
        have : ¬ (1024 ≤ row.val) := hge
        omega
      apply relResult_bind (rel_Array_index_usize Bool Bool Eq 1024#usize 1024#usize rfl a1 a2 ha row row rfl)
      intro b1 b2 hb
      apply relResult_bind
        (GenThm.AspisV2Client.aspis_prover.state_only_hiding.sample_mask_h1_padding_row agree
          H1 H2 RH d1 d2 hd e1 e2 he row row rfl b1 b2 hb dep dep rfl)
      rintro ⟨r1, e1'⟩ ⟨r2, e2'⟩ ⟨hr, he'⟩
      dsimp only [uncurry]
      apply relResult_bind (rel_Result_branch _ _ _ _ _ _ r1 r2 hr)
      intro cf1 cf2 hcf
      cases cf1 with
      | Continue val1 =>
        cases cf2 with
        | Break _ => cases hcf
        | Continue val2 =>
          apply relResult_bind (rel_Vec_push _ _ _ v1 v2 hv val1 val2 hcf)
          intro v1' v2' hv'
          simp only [lift, bind_ok]
          have hstep : (Std.Usize.wrapping_add row 1#usize).val = row.val + 1 := by
            have hmax : (1024 : Nat) < 2 ^ UScalarTy.Usize.numBits := usize_two_pow_gt_1024
            have h1 : (1#usize).val = 1 := rfl
            have hadd : (Std.Usize.wrapping_add row 1#usize).val =
                (row.val + (1#usize).val) % 2 ^ UScalarTy.Usize.numBits := by
              unfold Std.Usize.wrapping_add UScalar.wrapping_add UScalar.val
              exact BitVec.toNat_add row.bv (1#usize).bv
            rw [hadd, h1]
            exact Nat.mod_eq_of_lt (by omega)
          have hk' : 1024 - (Std.Usize.wrapping_add row 1#usize).val ≤ k := by omega
          exact sample_mask_h1_padding_from_aux agree H1 H2 RH d1 d2 hd a1 a2 ha dep
            k (Std.Usize.wrapping_add row 1#usize) e1' e2' he' v1' v2' hv' hk'
      | Break res1 =>
        cases cf2 with
        | Continue _ => cases hcf
        | Break res2 =>
          apply relResult_bind
            (rel_Result_from_residual _ _ _ _ _ _ _ _ _
              (core.convert.FromSame _) (core.convert.FromSame _)
              (rel_FromSame _ _ _) res1 res2 hcf)
          intro r1' r2' hr'
          exact relResult_ok ⟨hr', he'⟩

theorem AspisV2Client.aspis_prover.state_only_hiding.sample_mask_h1_padding_from
    (agree : ClientProverAgreement)
    (H1 H2 : Type) (RH : H1 → H2 → Prop)
    (d1 : _root_.AspisV2Client.aspis_core.digest.Digest32 H1)
    (d2 : _root_.AspisV2Prover.aspis_core.digest.Digest32 H2)
    (hd : GenRel.AspisV2Client.aspis_core.digest.Digest32 H1 H2 RH d1 d2)
    (e1 : _root_.AspisV2Client.aspis_prover.state_only_hiding.SeedExpander H1)
    (e2 : _root_.AspisV2Prover.aspis_prover.state_only_hiding.SeedExpander H2)
    (he : GenRel.AspisV2Client.aspis_prover.state_only_hiding.SeedExpander H1 H2 RH e1 e2)
    (v1 : alloc.vec.Vec _root_.AspisV2Client.aspis_core.field.QM31)
    (v2 : alloc.vec.Vec _root_.AspisV2Prover.aspis_core.field.QM31)
    (hv : RelVec GenRel.AspisV2Client.aspis_core.field.QM31 v1 v2)
    (row1 row2 : Usize) (hrow : row1 = row2)
    (a1 a2 : Std.Array Bool 1024#usize) (ha : RelArray Eq a1 a2)
    (dep1 dep2 : Usize) (hdep : dep1 = dep2) :
    RelResult
      (RelProd
        (RelCoreResult (RelVec GenRel.AspisV2Client.aspis_core.field.QM31)
          GenRel.AspisV2Client.aspis_prover.state_only_hiding.StateOnlyMaskBuildError)
        (GenRel.AspisV2Client.aspis_prover.state_only_hiding.SeedExpander H1 H2 RH))
      (_root_.AspisV2Client.aspis_prover.state_only_hiding.sample_mask_h1_padding_from d1 e1 v1 row1 a1 dep1)
      (_root_.AspisV2Prover.aspis_prover.state_only_hiding.sample_mask_h1_padding_from d2 e2 v2 row2 a2 dep2) := by
  subst hrow; subst hdep
  exact sample_mask_h1_padding_from_aux agree H1 H2 RH d1 d2 hd a1 a2 ha dep1
    (1024 - row1.val) row1 e1 e2 he v1 v2 hv (Nat.le_refl _)

end V2.ClientProof.Iso.GenThm

-- Phase 1c: all remaining pre-commit roots + `commit_c1_f5`
run_cmd liftTermElabM do
  let roots := [
    ``AspisV2Client.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1,
    ``AspisV2Client.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default,
    ``AspisV2Client.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore,
    ``AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest,
    ``AspisV2Client.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest,
    ``AspisV2Client.aspis_statement.pool_v1.f5w24_trace.Trace24.Insts.CoreCloneClone.clone,
    ``AspisV2Client.f5w24_prover.derive_salt_seed,
    ``AspisV2Client.aspis_core.field.M31.ZERO,
    ``AspisV2Client.aspis_core.field.M31.Insts.CoreCloneClone,
    ``AspisV2Client.aspis_core.field.M31.Insts.CoreFmtDebug,
    ``AspisV2Client.aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy,
    ``AspisV2Client.transport.Variant.coefficients,
    ``AspisV2Client.aspis_core.r0.merkle.C1_TAG,
    ``AspisV2Client.aspis_core.r0.merkle.C2_TAG,
    ``ClientHash.AspisV2Client.f5w24_prover.commit_c1_f5
  ]
  let mut st : IsoState := {}
  for r in roots do
    let (thm, st') ← (proveDecl r).run st
    st := st'
    logInfo m!"OK {thm} (new={st.proved.toList.length}, indRels={st.indRels.toList.length})"

#print axioms V2.ClientProof.Iso.GenThm.ClientHash.AspisV2Client.f5w24_prover.commit_c1_f5
