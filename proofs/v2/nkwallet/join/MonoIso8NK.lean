import nkwallet.join.IsoBatch8bNK
import WorkerEquivalence

noncomputable section
namespace V2.ClientProof.Iso8NK
open V2.ClientProof V2.ClientProof.Iso V2.ClientProof.Iso8
open Aeneas Aeneas.Std Result ControlFlow
open V2.ClientProof V2.Coupling V2.ProverRefine2 V2.Sound.RO V2.Sound.RO.Exchange

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! ## Host Digest32, Statement, Trace, Secrets, and Error Bridges -/

private theorem relSlice_relSlice_eq {A : Type} {s1 s2 : Slice (Slice A)}
    (h : RelSlice (RelSlice Eq) s1 s2) : s1 = s2 :=
  eq_of_relSlice_sub (fun _ _ h' => (relSlice_eq_iff _ _).mp h') h

private theorem relHost_refl (H : MultiRho3.Hash) :
    ∀ p1 p2, RelSlice (RelSlice Eq) p1 p2 →
      RelResult (RelArray Eq) (host H p1) (host H p2) := by
  intro p1 p2 hp
  have heq : p1 = p2 := relSlice_relSlice_eq hp
  subst heq
  exact relResult_refl (relArray_refl fun _ => rfl) _

private theorem relFast_refl (H : MultiRho3.Hash) :
    ∀ s1 s2, RelSlice Eq s1 s2 →
      RelResult (RelArray Eq) (fast H s1) (fast H s2) := by
  intro s1 s2 hs
  have heq : s1 = s2 := (relSlice_eq_iff _ _).mp hs
  subst heq
  exact relResult_refl (relArray_refl fun _ => rfl) _

theorem rel_Host_Digest32 (H : MultiRho3.Hash) :
    GenRel8NK.AspisV2Client.aspis_core.digest.Digest32
      AspisV2Client.f5w24_prover.Host Unit (fun _ _ => True)
      (ClientHashNK.AspisV2ClientPin8.f5w24_prover.Host.Insts.Aspis_coreDigestDigest32 (host H) (fast H))
      (pureDigest32 (block ∘ H)) := by
  refine ⟨⟨fun _ _ _ => relResult_ok trivial, fun _ _ _ _ _ _ => relResult_ok trivial⟩,
    fun _ _ _ p1 p2 hp => ?_,
    fun _ _ _ p1 p2 hp _ _ _ => ?_⟩
  · have heq : p1 = p2 := relSlice_relSlice_eq hp
    subst heq
    exact relResult_ok (relArray_refl (fun _ => rfl) _)
  · have heq : p1 = p2 := relSlice_relSlice_eq hp
    subst heq
    exact relResult_ok (relArray_refl (fun _ => rfl) _)

private theorem relArray_m31_refl {n : Usize} (a : Std.Array AspisV2Client.aspis_core.field.M31 n) :
    RelArray Eq a a :=
  relArray_refl (fun _ => rfl) a

private theorem relArray_u8_refl {n : Usize} (a : Std.Array U8 n) :
    RelArray Eq a a :=
  relArray_refl (fun _ => rfl) a

theorem rel_statement (s : CPublic) :
    GenRel8NK.AspisV2Client.aspis_statement.pool_v1.f5w24_types.PairForestTerminalStatement24
      s (statement s) := by
  cases s with
  | mk pay tr =>
    refine ⟨?_, ?_⟩
    · cases pay with
      | PrivateTransfer p =>
        exact ⟨relArray_u8_refl _, relArray_u8_refl _, rfl, relArray_m31_refl _,
          relArray_m31_refl _, rfl, relArray_m31_refl _,
          relArray_m31_refl _, rfl, relArray_u8_refl _, relArray_u8_refl _, rfl⟩
      | Withdrawal p =>
        exact ⟨relArray_u8_refl _, relArray_u8_refl _, rfl, relArray_m31_refl _,
          relArray_m31_refl _, rfl, rfl, relArray_u8_refl _,
          relArray_m31_refl _, rfl, relArray_u8_refl _, relArray_u8_refl _, rfl⟩
    · refine ⟨⟨relArray_u8_refl _, relArray_u8_refl _, rfl, rfl, relArray_m31_refl _,
        relArray_refl (fun _ => relArray_m31_refl _) _⟩,
        ⟨rfl, relArray_m31_refl _, relArray_refl (fun _ => relArray_m31_refl _) _⟩, rfl, rfl⟩

theorem rel_trace (t : CTrace) :
    GenRel8NK.AspisV2Client.aspis_statement.pool_v1.f5w24_trace.Trace24 t (trace t) :=
  ⟨relArray_refl (fun _ => relVec_refl (fun _ => rfl) _) _,
   relArray_refl (fun _ => relVec_refl (fun _ => rfl) _) _⟩

theorem rel_exactSecrets (x : Seeded.Inputs)
    (c : Seeded.CSecrets) (p : Seeded.PSecrets) (h : Seeded.exactSecrets x c p) :
    GenRel8NK.AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets c p := by
  rcases h with ⟨hmn1, hmn2, hf, hl⟩
  refine ⟨?_, hf, hl⟩
  change RelArray Eq c.mask_nonce p.mask_nonce
  rw [hmn1, hmn2]; exact relArray_u8_refl _

theorem rel_Error_eq (e1 : AspisV2Client.verifier.Error) (e2 : AspisV2Prover.verifier.Error)
    (h : GenRel8NK.AspisV2Client.verifier.Error e1 e2) :
    Coordinator.error e1 = e2 := by
  cases e1 <;> cases e2 <;> first | rfl | exact False.elim h

theorem finish_eq_of_relResult
    (ans1 : Result (core.result.Result (alloc.vec.Vec U8 × Std.Array Usize 4#usize) AspisV2Client.verifier.Error))
    (ans2 : Result (core.result.Result (alloc.vec.Vec U8 × Std.Array Usize 4#usize) AspisV2Prover.verifier.Error))
    (h : RelResult (RelCoreResult (RelProd (RelVec Eq) (RelArray Eq)) GenRel8NK.AspisV2Client.verifier.Error) ans1 ans2) :
    Coupling.Fourteen.Worker.serial (Coordinator.finish ans1) = ans2 := by
  change (match ans1.match with
    | .ok r => Coordinator.convert r
    | .vis (.fail e) _ => Result.fail e
    | .div => Result.div) = ans2
  cases ans1 with
  | div =>
    cases ans2 with
    | div => simp [Result.match.div]
    | ret _ => simp [RelResult, Result.match.div, Result.match.ok] at h
    | vis _ _ => simp [RelResult, Result.match.div, Result.match.vis] at h
  | vis e1 k1 =>
    cases ans2 with
    | div => simp [RelResult, Result.match.div, Result.match.vis] at h
    | ret _ => simp [RelResult, Result.match.ok, Result.match.vis] at h
    | vis e2 k2 =>
      simp only [RelResult, Result.match.vis] at h
      subst h
      cases e1 with
      | fail err =>
        simp only [Result.match.vis]
        unfold Result.fail
        congr 1
        funext a
        nomatch a
  | ret r1 =>
    cases ans2 with
    | div => simp [RelResult, Result.match.div, Result.match.ok] at h
    | vis _ _ => simp [RelResult, Result.match.ok, Result.match.vis] at h
    | ret r2 =>
      simp only [RelResult, Result.match.ok] at h
      simp only [Result.match.ok]
      cases r1 with
      | Ok p1 =>
        cases r2 with
        | Err _ => cases h
        | Ok p2 =>
          rcases p1 with ⟨b1, q1⟩
          rcases p2 with ⟨b2, q2⟩
          rcases h with ⟨hb, hq⟩
          have hb' : b1 = b2 := (relVec_eq_iff _ _).mp hb
          have hq' : q1 = q2 := (relArray_eq_iff _ _).mp hq
          subst hb'; subst hq'
          rfl
      | Err e1 =>
        cases r2 with
        | Ok _ => cases h
        | Err e2 =>
          have he : Coordinator.error e1 = e2 := rel_Error_eq e1 e2 h
          rw [Coordinator.convert, he]

/-! ## SharedLoPoints Bridge from `WorkerScratch24.new` and Prover `SharedLoPoints.new` -/

theorem sharedLo_from_new (agree : TryReserveAllocations)
    (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (hw : AspisV2Client.f5w24_prover.WorkerScratch24.new = .ok (.Ok w))
    (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (large : AspisV2Prover.f5w24_prover.SharedLoPoints.new 1024#usize = .ok (.Ok lo))
    (small : AspisV2Prover.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hi)) :
    GenRel8NK.AspisV2Client.f5w24_prover.SharedLoPoints w.shared1024 lo ∧
    ∃ hiC, AspisV2Client.f5w24_prover.SharedLoPoints.new 256#usize = .ok (.Ok hiC) ∧
      GenRel8NK.AspisV2Client.f5w24_prover.SharedLoPoints hiC hi := by
  constructor
  · have h1024c := (V2.ClientProof.Interval.Split.worker_unpack w hw).1
    have hsb : AspisV2Client.f5w24_prover.STREAM_BLOCK = 1024#usize := by
      unfold AspisV2Client.f5w24_prover.STREAM_BLOCK; rfl
    rw [hsb] at h1024c
    have hrel := GenThm8NK.AspisV2ClientPin8.f5w24_prover.SharedLoPoints.new agree 1024#usize 1024#usize rfl sharedLenValid_1024
    rw [NKWallet.WorkerParityNK.eq_f5w24_prover_SharedLoPoints_new, NKWallet.ProverParityNK.eq_f5w24_prover_SharedLoPoints_new] at hrel
    rw [h1024c, large] at hrel
    simpa [RelResult, Result.match.ok, RelCoreResult] using hrel
  · have hrel := GenThm8NK.AspisV2ClientPin8.f5w24_prover.SharedLoPoints.new agree 256#usize 256#usize rfl sharedLenValid_256
    rw [NKWallet.WorkerParityNK.eq_f5w24_prover_SharedLoPoints_new, NKWallet.ProverParityNK.eq_f5w24_prover_SharedLoPoints_new] at hrel
    rw [small] at hrel
    cases hc : AspisV2Client.f5w24_prover.SharedLoPoints.new 256#usize with
    | div => rw [hc] at hrel; simp [RelResult, Result.match.div, Result.match.ok] at hrel
    | vis _ _ => rw [hc] at hrel; simp [RelResult, Result.match.vis, Result.match.ok] at hrel
    | ret r =>
      rw [hc] at hrel
      simp only [RelResult, Result.match.ok] at hrel
      cases r with
      | Err _ => cases hrel
      | Ok hiC => exact ⟨hiC, rfl, hrel⟩

/-! ## Monolithic Client-to-Prover Equivalence (`withSecretsMono` ↔ `withSecrets`) -/

private theorem rel_from_residual_err
    (res1 : core.result.Result Never AspisV2Client.verifier.Error)
    (res2 : core.result.Result Never AspisV2Prover.verifier.Error)
    (hres : RelCoreResult Eq GenRel8NK.AspisV2Client.verifier.Error res1 res2) :
    RelResult
      (RelCoreResult (RelProd (RelVec Eq) (RelArray Eq)) GenRel8NK.AspisV2Client.verifier.Error)
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (alloc.vec.Vec U8 × Std.Array Usize 4#usize) (core.convert.FromSame _) res1)
      (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (alloc.vec.Vec U8 × Std.Array Usize 4#usize) (core.convert.FromSame _) res2) :=
  rel_Result_from_residual _ _ _ _ _ _ _ _ _
    (core.convert.FromSame _) (core.convert.FromSame _) (rel_FromSame _ _ _) res1 res2 hres

theorem monoEqProver (agree : TryReserveAllocations) (H : MultiRho3.Hash)
    (s : CPublic) (t : CTrace)
    (loC hiC : AspisV2Client.f5w24_prover.SharedLoPoints)
    (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (hlo : GenRel8NK.AspisV2Client.f5w24_prover.SharedLoPoints loC lo)
    (hhi : GenRel8NK.AspisV2Client.f5w24_prover.SharedLoPoints hiC hi)
    (v : alloc.vec.Vec U8) (x : Seeded.Inputs)
    (c : Seeded.CSecrets) (p : Seeded.PSecrets)
    (hsec : GenRel8NK.AspisV2Client.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets c p) :
    RelResult
      (RelCoreResult (RelProd (RelVec Eq) (RelArray Eq)) GenRel8NK.AspisV2Client.verifier.Error)
      (ClientHashNK.AspisV2ClientPin8.f5w24_prover.withSecretsMono (host H) (fast H) s t loC hiC v x c)
      (OpenHashPin8.AspisV2ProverPin8.f5w24_prover.withSecrets (host H) (fast H)
        (pureDigest32 (block ∘ H)) (statement s) (trace t) lo hi () v x p) := by
  obtain ⟨a, a1, ctx_bytes, binding, a2, a3⟩ := x
  delta ClientHashNK.AspisV2ClientPin8.f5w24_prover.withSecretsMono
        OpenHashPin8.AspisV2ProverPin8.f5w24_prover.withSecrets
  dsimp only
  have hDig := rel_Host_Digest32 H
  have hNS := GenThm8NK.AspisV2ClientPin8.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.Aspis_proverState_only_hidingStateOnlyMaskNonceStore agree
  have hCl1 : RelFnOnce (fun _ _ => True) GenRel8NK.AspisV2Client.aspis_prover.state_only_hiding.StateOnlyMaskBuildError
      GenRel8NK.AspisV2Client.verifier.Error
      AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
      (AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError (pureDigest32 (block ∘ H))) :=
    fun _ _ _ _ _ _ => relResult_ok trivial
  have hCl2 : RelFnOnce (fun _ _ => True) GenRel8NK.AspisV2Client.aspis_prover.state_only_hiding.StateOnlyMaskBuildError
      GenRel8NK.AspisV2Client.verifier.Error
      AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
      (AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_2.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError (pureDigest32 (block ∘ H))) :=
    fun _ _ _ _ _ _ => relResult_ok trivial
  have hCl3 : RelFnOnce (fun _ _ => True) GenRel8NK.AspisV2Client.aspis_prover.state_only_hiding.StateOnlyMaskBuildError
      GenRel8NK.AspisV2Client.verifier.Error
      AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
      (AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_3.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError (pureDigest32 (block ∘ H))) :=
    fun _ _ _ _ _ _ => relResult_ok trivial
  have hCl4 : RelFnOnce (fun _ _ => True) GenRel8NK.AspisV2Client.aspis_prover.state_only_hiding.StateOnlyMaskBuildError
      GenRel8NK.AspisV2Client.verifier.Error
      AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
      (AspisV2ProverPin8.f5w24_prover.prove_f5w24_attempt.closure_4.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError (pureDigest32 (block ∘ H))) :=
    fun _ _ _ _ _ _ => relResult_ok trivial
  -- Step 1: context
  apply relResult_bind
    (GenThm8NK.AspisV2ClientPin8.aspis_core.state_only_hiding.StateOnlyHidingContext.pool_v1_pair_forest_v1 agree
      a a (relArray_u8_refl _) a1 a1 (relArray_u8_refl _))
  intro ctx1 ctx2 hctx
  -- Step 2: nonce_store
  apply relResult_bind
    (GenThm8NK.AspisV2ClientPin8.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore.Insts.CoreDefaultDefault.default agree)
  intro ns1 ns2 hns
  -- Step 3: reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
  apply relResult_bind
    (GenThm8NK.AspisV2ClientPin8.aspis_prover.state_only_entropy.StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
      agree
      AspisV2Client.f5w24_prover.Host Unit (fun _ _ => True)
      AspisV2Client.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore
      AspisV2Prover.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore
      GenRel8NK.AspisV2Client.aspis_prover.state_only_hiding.InMemoryStateOnlyMaskNonceStore
      _ _ hDig _ _ hNS c p hsec () () trivial binding binding (relArray_u8_refl _) ctx1 ctx2 hctx ns1 ns2 hns)
  rintro ⟨r2c, _⟩ ⟨r2p, _⟩ ⟨hr2, _⟩
  dsimp only [uncurry]
  -- Step 4: map_err + branch
  apply relResult_bind (rel_Result_map_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCl1 r2c r2p hr2 () () trivial)
  intro r3c r3p hr3
  apply relResult_bind (rel_Result_branch _ _ _ _ _ _ r3c r3p hr3)
  intro cf1c cf1p hcf1
  cases cf1c with
  | Break res1 =>
    cases cf1p with | Continue _ => cases hcf1 | Break res2 => exact rel_from_residual_err res1 res2 hcf1
  | Continue val1c =>
    cases cf1p with
    | Break _ => cases hcf1
    | Continue val1p =>
      rcases val1c with ⟨resC, _⟩; rcases val1p with ⟨resP, _⟩; rcases hcf1 with ⟨hres, _⟩
      -- Step 5: leaf salt 126
      apply relResult_bind
        (GenThm8NK.AspisV2ClientPin8.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
          agree _ _ _ _ _ hDig resC resP hres () () trivial ctx1 ctx2 hctx 126#u8 126#u8 rfl 0#u32 0#u32 rfl)
      intro r4c r4p hr4
      apply relResult_bind (rel_Result_map_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCl2 r4c r4p hr4 () () trivial)
      intro r5c r5p hr5
      apply relResult_bind (rel_Result_branch _ _ _ _ _ _ r5c r5p hr5)
      intro cf2c cf2p hcf2
      cases cf2c with
      | Break res1 =>
        cases cf2p with | Continue _ => cases hcf2 | Break res2 => exact rel_from_residual_err res1 res2 hcf2
      | Continue val2c =>
        cases cf2p with
        | Break _ => cases hcf2
        | Continue val2p =>
          -- Step 6: leaf salt 127
          apply relResult_bind
            (GenThm8NK.AspisV2ClientPin8.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
              agree _ _ _ _ _ hDig resC resP hres () () trivial ctx1 ctx2 hctx 127#u8 127#u8 rfl 0#u32 0#u32 rfl)
          intro r6c r6p hr6
          apply relResult_bind (rel_Result_map_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCl3 r6c r6p hr6 () () trivial)
          intro r7c r7p hr7
          apply relResult_bind (rel_Result_branch _ _ _ _ _ _ r7c r7p hr7)
          intro cf3c cf3p hcf3
          cases cf3c with
          | Break res1 =>
            cases cf3p with | Continue _ => cases hcf3 | Break res2 => exact rel_from_residual_err res1 res2 hcf3
          | Continue val3c =>
            cases cf3p with
            | Break _ => cases hcf3
            | Continue val3p =>
              -- Step 7: clone trace + apply_hiding_noise_24
              apply relResult_bind
                (GenThm8NK.AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.Trace24.Insts.CoreCloneClone.clone
                  agree t (trace t) (rel_trace t))
              intro tc tp htr
              apply relResult_bind
                (GenThm8NK.AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_trace.apply_hiding_noise_24
                  agree _ _ _ _ _ hDig tc tp htr () () trivial val2c val2p hcf2)
              intro noisedC noisedP hnoised
              simp only [lift, bind_ok]
              -- Step 8: derive_balanced_d
              have hCtxSlice : RelSlice Eq (Std.Array.to_slice ctx_bytes) (Std.Array.to_slice ctx_bytes) :=
                relSlice_refl (fun _ => rfl) _
              have hActMask : RelArray Eq
                  AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
                  AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24 := by
                unfold AspisV2ClientPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
                  AspisV2ProverPin8.aspis_statement.pool_v1.f5w24_copy.ACTIVE_ROW_MASKS_24
                exact relArray_refl (fun _ => rfl) _
              apply relResult_bind
                (GenThm8NK.AspisV2ClientPin8.f5w24_prover.derive_balanced_d
                  agree _ _ _ _ _ hDig () () trivial val3c val3p hcf3 _ _ hCtxSlice _ _ hActMask)
              intro r8c r8p hr8
              apply relResult_bind (rel_Result_branch _ _ _ _ _ _ r8c r8p hr8)
              intro cf4c cf4p hcf4
              cases cf4c with
              | Break res1 =>
                cases cf4p with | Continue _ => cases hcf4 | Break res2 => exact rel_from_residual_err res1 res2 hcf4
              | Continue val4c =>
                cases cf4p with
                | Break _ => cases hcf4
                | Continue val4p =>
                  -- Step 9: derive_balanced_h_padding (H1)
                  apply relResult_bind
                    (GenThm8NK.AspisV2ClientPin8.f5w24_prover.derive_balanced_h_padding
                      agree _ _ _ _ _ hDig () () trivial _ _ (relSlice_refl (fun _ => rfl) _)
                      val3c val3p hcf3 _ _ hCtxSlice _ _ hActMask)
                  intro r9c r9p hr9
                  apply relResult_bind (rel_Result_branch _ _ _ _ _ _ r9c r9p hr9)
                  intro cf5c cf5p hcf5
                  cases cf5c with
                  | Break res1 =>
                    cases cf5p with | Continue _ => cases hcf5 | Break res2 => exact rel_from_residual_err res1 res2 hcf5
                  | Continue val5c =>
                    cases cf5p with
                    | Break _ => cases hcf5
                    | Continue val5p =>
                      -- Step 10: derive_balanced_h_padding (H2)
                      apply relResult_bind
                        (GenThm8NK.AspisV2ClientPin8.f5w24_prover.derive_balanced_h_padding
                          agree _ _ _ _ _ hDig () () trivial _ _ (relSlice_refl (fun _ => rfl) _)
                          val3c val3p hcf3 _ _ hCtxSlice _ _ hActMask)
                      intro r10c r10p hr10
                      apply relResult_bind (rel_Result_branch _ _ _ _ _ _ r10c r10p hr10)
                      intro cf6c cf6p hcf6
                      cases cf6c with
                      | Break res1 =>
                        cases cf6p with | Continue _ => cases hcf6 | Break res2 => exact rel_from_residual_err res1 res2 hcf6
                      | Continue val6c =>
                        cases cf6p with
                        | Break _ => cases hcf6
                        | Continue val6p =>
                          -- Step 11: allocate base_rows and base_coeffs
                          have hM31Clone := GenThm8NK.AspisV2ClientPin8.aspis_core.field.M31.Insts.CoreCloneClone agree
                          have hArrClone := rel_CloneArray _ _ Eq 1024#usize 1024#usize rfl _ _ hM31Clone
                          have hBoxDebug := rel_box_slice_array_m31_debug
                          have hZeroRow : RelArray Eq
                              (Std.Array.repeat 1024#usize AspisV2ClientPin8.aspis_core.field.M31.ZERO)
                              (Std.Array.repeat 1024#usize AspisV2ProverPin8.aspis_core.field.M31.ZERO) :=
                            rel_Array_repeat _ _ Eq 1024#usize 1024#usize rfl _ _
                              (GenThm8NK.AspisV2ClientPin8.aspis_core.field.M31.ZERO agree)
                          apply relResult_bind
                            (rel_vec_from_elem _ _ (RelArray Eq) _ _ hArrClone _ _ hZeroRow 27#usize 27#usize rfl)
                          intro vc vp hvc
                          apply relResult_bind (rel_vec_into_boxed_slice_array_m31 vc vp hvc)
                          intro s21c s21p hs21
                          apply relResult_bind (rel_box_array_try_from_array_m31 s21c s21p hs21)
                          intro r11c r11p hr11
                          apply relResult_bind (rel_Result_unwrap _ _ _ _ _ _ _ _ hBoxDebug r11c r11p hr11)
                          intro br0c br0p hbr0
                          apply relResult_bind
                            (rel_vec_from_elem _ _ (RelArray Eq) _ _ hArrClone _ _ hZeroRow 27#usize 27#usize rfl)
                          intro v1c v1p hv1
                          apply relResult_bind (rel_vec_into_boxed_slice_array_m31 v1c v1p hv1)
                          intro s22c s22p hs22
                          apply relResult_bind (rel_box_array_try_from_array_m31 s22c s22p hs22)
                          intro r12c r12p hr12
                          apply relResult_bind (rel_Result_unwrap _ _ _ _ _ _ _ _ hBoxDebug r12c r12p hr12)
                          intro bc0c bc0p hbc0
                          -- Step 12: start_attempt_loop ↔ prove_f5w24_attempt_loop
                          apply relResult_bind
                            (GenThm8NK.AspisV2ClientPin8.f5w24_prover.ProverSessionC1.start_attempt_loop agree
                              _ _ ⟨rfl, rfl⟩ noisedC noisedP hnoised br0c br0p hbr0 bc0c bc0p hbc0)
                          rintro ⟨br1c, bc1c⟩ ⟨br1p, bc1p⟩ ⟨hbr1, hbc1⟩
                          dsimp only [uncurry]
                          -- Step 13: Variant.coefficients
                          apply relResult_bind
                            (GenThm8NK.AspisV2ClientPin8.transport.Variant.coefficients agree
                              _ _ (RelArray Eq) _ _ (GenThm8NK.AspisV2ClientPin8.aspis_core.field.quintic.Quintic.Insts.CoreMarkerCopy agree)
                              AspisV2Client.transport.Variant.S2 AspisV2Prover.transport.Variant.S2 trivial val4c val4p hcf4)
                          intro a6c a6p ha6
                          -- Step 14: leaf salt 125
                          apply relResult_bind
                            (GenThm8NK.AspisV2ClientPin8.aspis_prover.state_only_entropy.ReservedStateOnlyAttemptSecrets.derive_pool_v1_leaf_salt_with_digest
                              agree _ _ _ _ _ hDig resC resP hres () () trivial ctx1 ctx2 hctx 125#u8 125#u8 rfl 0#u32 0#u32 rfl)
                          intro r13c r13p hr13
                          apply relResult_bind (rel_Result_map_err _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCl4 r13c r13p hr13 () () trivial)
                          intro r14c r14p hr14
                          apply relResult_bind (rel_Result_branch _ _ _ _ _ _ r14c r14p hr14)
                          intro cf7c cf7p hcf7
                          cases cf7c with
                          | Break res1 =>
                            cases cf7p with | Continue _ => cases hcf7 | Break res2 => exact rel_from_residual_err res1 res2 hcf7
                          | Continue val7c =>
                            cases cf7p with
                            | Break _ => cases hcf7
                            | Continue val7p =>
                              -- Step 15: derive_salt_seed × 3
                              apply relResult_bind
                                (GenThm8NK.AspisV2ClientPin8.f5w24_prover.derive_salt_seed agree
                                  _ _ _ _ _ hDig () () trivial val7c val7p hcf7 _ _ hCtxSlice _ _
                                  (GenThm8NK.AspisV2ClientPin8.aspis_core.r0.merkle.C1_TAG agree))
                              intro c1sc c1sp hc1s
                              apply relResult_bind
                                (GenThm8NK.AspisV2ClientPin8.f5w24_prover.derive_salt_seed agree
                                  _ _ _ _ _ hDig () () trivial val7c val7p hcf7 _ _ hCtxSlice _ _
                                  (GenThm8NK.AspisV2ClientPin8.aspis_core.r0.merkle.C2_TAG agree))
                              intro c2sc c2sp hc2s
                              apply relResult_bind
                                (GenThm8NK.AspisV2ClientPin8.f5w24_prover.derive_salt_seed agree
                                  _ _ _ _ _ hDig () () trivial val7c val7p hcf7 _ _ hCtxSlice 114#u8 114#u8 rfl)
                              intro fsc fsp hfs
                              -- Step 16: commit_c1_f5
                              apply relResult_bind
                                (GenThm8NK.ClientHashNK.AspisV2ClientPin8.f5w24_prover.commit_c1_f5 agree
                                  (host H) (host H) (relHost_refl H) (fast H) (fast H) (relFast_refl H)
                                  _ _ _ _ _ hDig () () trivial true true rfl loC lo hlo bc1c bc1p hbc1 a6c a6p ha6 c1sc c1sp hc1s)
                              intro r15c r15p hr15
                              apply relResult_bind (rel_Result_branch _ _ _ _ _ _ r15c r15p hr15)
                              intro cf8c cf8p hcf8
                              cases cf8c with
                              | Break res1 =>
                                cases cf8p with | Continue _ => cases hcf8 | Break res2 => exact rel_from_residual_err res1 res2 hcf8
                              | Continue val8c =>
                                cases cf8p with
                                | Break _ => cases hcf8
                                | Continue val8p =>
                                  -- Step 17: commit_helpers
                                  exact GenThm8NK.ClientHashNK.AspisV2ClientPin8.f5w24_prover.commit_helpers agree
                                    (host H) (host H) (relHost_refl H) (fast H) (fast H) (relFast_refl H)
                                    _ _ _ _ _ hDig s (statement s) (rel_statement s) () () trivial true true rfl
                                    loC lo hlo hiC hi hhi c1sc c1sp hc1s c2sc c2sp hc2s fsc fsp hfs
                                    val8c val8p hcf8 bc1c bc1p hbc1 a6c a6p ha6 v v (relVec_refl (fun _ => rfl) v)
                                    noisedC noisedP hnoised br1c br1p hbr1 val4c val4p hcf4 val5c val5p hcf5 val6c val6p hcf6

/-! ## Complete Elimination of `Seeded.reservedSuffix` -/

theorem reservedSuffix8_of_alloc_nk
    (H : MultiRho3.Hash) (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (s : CPublic) (t : CTrace)
    (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (alloc : HonestDeviceAllocations8 w lo hi)
    (seed : Interval.Seed) :
    Seeded.NK.reservedSuffix7NK H w s t lo hi seed := by
  intro v _ x _ _ c p hexact _ _
  obtain ⟨hlo, hiC, hhiC, hhi⟩ := sharedLo_from_new alloc.try_reserve w alloc.worker_scratch lo hi
    alloc.shared_lo_1024 alloc.shared_lo_256
  have hreq : ∀ st b sa,
      ClientHashNK.AspisV2ClientPin8.f5w24_prover.withSecrets (host H) (fast H) s t v x c =
        .ok (.Ok (st, b, sa)) → Interval.reversals :=
    fun _ _ _ _ => bitReversalTotal_proved
  rw [Interval.Split.NK.remainingEqMono_of_reqNK H drop_transparent_proved w alloc.worker_scratch hiC hhiC s t v x c hreq]
  exact finish_eq_of_relResult _ _
    (monoEqProver alloc.try_reserve H s t w.shared1024 hiC lo hi hlo hhi v x c p (rel_exactSecrets x c p hexact))

theorem serialEqNK
    (H : MultiRho3.Hash) (w : AspisV2Client.f5w24_prover.WorkerScratch24)
    (s : CPublic) (t : CTrace)
    (lo hi : AspisV2Prover.f5w24_prover.SharedLoPoints)
    (alloc : HonestDeviceAllocations8 w lo hi)
    (master : Digest) (i : Fin 8) (v : Interval.Output)
    (enc : s.encode_public_bytes = .ok (.Ok v)) :
    Fourteen.Worker.serial (Dispatch.NK.stagesNK H (Workspace.fresh w) s t
      (block (MultiRho3.attemptSeed H master i)) false) =
    Coupling.NK.trial H (statement s) (trace t) master lo hi i :=
  Seeded.NK.attemptNK H w s t lo hi master i v enc
    (Seeded.NK.includeErrorsNK H w s t lo hi _
      (Seeded.NK.checkedNK H w s t lo hi _
        (Seeded.NK.resumeBoth7NK H w s t lo hi _
          (reservedSuffix8_of_alloc_nk H w s t lo hi alloc _))))

#print axioms reservedSuffix8_of_alloc_nk
#print axioms serialEqNK
end V2.ClientProof.Iso8NK
