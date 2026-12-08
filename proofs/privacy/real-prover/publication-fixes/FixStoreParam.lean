import R2LEffectsPreludeModel
import R2LEffectsReserveMap
import R2LEffectsEquality
import R2LGluePureHelpers14

/-!
# FixStoreParam — Store Parametricity of Emitted `prove_masked_attempt_timed_with_digest`

Lightweight module (no `R2LRepairJoinTarget`, no `ManySpend`): proves directly on the emitted
`client-default` code that for ANY two store types `S T : Type` and instances
`stS : StateOnlyMaskNonceStore S`, `stT : StateOnlyMaskNonceStore T`, whenever `stS.reserve`
and `stT.reserve` return the same Boolean `b` (with next stores `s'` and `t'`),
`prover.prove_masked_attempt_timed_with_digest` under `stS` equals `attemptStoreMap (fun _ => s')`
of `prover.prove_masked_attempt_timed_with_digest` under `stT`.
Zero new axioms, zero new stdlib rows.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

noncomputable section
namespace PTOP.R2L.FixStore

open Classical
open Aeneas Aeneas.Std Result ProverAspis
open PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open PTOP.R2L PTOP.R2L.Glue

/-! ## 1. Polymorphic `from_fn` Closure Helpers -/

theorem from_fn_closure2_eq_gen {S : Type}
    (st : StateOnlyMaskNonceStore S)
    (v : alloc.vec.Vec aspis_core.field.QM31)
    (hv : v.val.length = (1024#usize).val)
    {C : Type} (AttemptCheckInst : prover.AttemptCheck C) :
    core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        PTOP.R2L.oracleDigest AttemptCheckInst st) v =
      Result.ok (Array.from v.val hv) := by
  have hsp := core.array.from_fn.spec 1024#usize
    (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      PTOP.R2L.oracleDigest AttemptCheckInst st)
    v (fun _ g => g = v) (fun j x => ∃ hj : j < v.val.length, x = v.val[j]'hj) rfl
    (by
      intro i g hi hg
      subst hg
      change (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        PTOP.R2L.oracleDigest AttemptCheckInst st g i) ⦃ _ => _ ⦄
      unfold prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      have hi_len : i.val < g.val.length := by omega
      have hi_slice : i.val < g.slice.val.length := hi_len
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31) g i =
          Result.ok (g.val[i.val]'hi_len) := by
        simp only [alloc.vec.Vec.index, Slice.index_usize, alloc.vec.Vec.deref,
          Slice.getElem?_Usize_eq]
        rw [List.getElem?_eq_getElem hi_slice]
        rfl
      simp only [hidx, bind_ok, Aeneas.Std.WP.spec_ok]
      exact ⟨⟨hi_len, rfl⟩, rfl⟩)
  obtain ⟨a, ha, hpost⟩ := exists_of_wp_spec hsp
  rw [ha]
  congr 1
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · rw [a.property, Array.from_val, hv]
  · intro j hj1 hj2
    obtain ⟨hjv, heq⟩ := hpost j hj1
    simpa [Array.from_val] using heq

theorem from_fn_closure3_eq_gen {S : Type}
    (st : StateOnlyMaskNonceStore S)
    (v : alloc.vec.Vec aspis_core.field.QM31)
    (hv : v.val.length = (1024#usize).val)
    {C : Type} (AttemptCheckInst : prover.AttemptCheck C) :
    core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        PTOP.R2L.oracleDigest AttemptCheckInst st) v =
      Result.ok (Array.from v.val hv) := by
  have hsp := core.array.from_fn.spec 1024#usize
    (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      PTOP.R2L.oracleDigest AttemptCheckInst st)
    v (fun _ g => g = v) (fun j x => ∃ hj : j < v.val.length, x = v.val[j]'hj) rfl
    (by
      intro i g hi hg
      subst hg
      change (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        PTOP.R2L.oracleDigest AttemptCheckInst st g i) ⦃ _ => _ ⦄
      unfold prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      have hi_len : i.val < g.val.length := by omega
      have hi_slice : i.val < g.slice.val.length := hi_len
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31) g i =
          Result.ok (g.val[i.val]'hi_len) := by
        simp only [alloc.vec.Vec.index, Slice.index_usize, alloc.vec.Vec.deref,
          Slice.getElem?_Usize_eq]
        rw [List.getElem?_eq_getElem hi_slice]
        rfl
      simp only [hidx, bind_ok, Aeneas.Std.WP.spec_ok]
      exact ⟨⟨hi_len, rfl⟩, rfl⟩)
  obtain ⟨a, ha, hpost⟩ := exists_of_wp_spec hsp
  rw [ha]
  congr 1
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · rw [a.property, Array.from_val, hv]
  · intro j hj1 hj2
    obtain ⟨hjv, heq⟩ := hpost j hj1
    simpa [Array.from_val] using heq

theorem from_fn_closure4_eq_gen {S : Type}
    (st : StateOnlyMaskNonceStore S)
    (v : alloc.vec.Vec aspis_core.field.QM31)
    (hv : v.val.length = (1024#usize).val)
    {C : Type} (AttemptCheckInst : prover.AttemptCheck C) :
    core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        PTOP.R2L.oracleDigest AttemptCheckInst st) v =
      Result.ok (Array.from v.val hv) := by
  have hsp := core.array.from_fn.spec 1024#usize
    (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
      PTOP.R2L.oracleDigest AttemptCheckInst st)
    v (fun _ g => g = v) (fun j x => ∃ hj : j < v.val.length, x = v.val[j]'hj) rfl
    (by
      intro i g hi hg
      subst hg
      change (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
        PTOP.R2L.oracleDigest AttemptCheckInst st g i) ⦃ _ => _ ⦄
      unfold prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31.call_mut
      have hi_len : i.val < g.val.length := by omega
      have hi_slice : i.val < g.slice.val.length := hi_len
      have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31) g i =
          Result.ok (g.val[i.val]'hi_len) := by
        simp only [alloc.vec.Vec.index, Slice.index_usize, alloc.vec.Vec.deref,
          Slice.getElem?_Usize_eq]
        rw [List.getElem?_eq_getElem hi_slice]
        rfl
      simp only [hidx, bind_ok, Aeneas.Std.WP.spec_ok]
      exact ⟨⟨hi_len, rfl⟩, rfl⟩)
  obtain ⟨a, ha, hpost⟩ := exists_of_wp_spec hsp
  rw [ha]
  congr 1
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem
  · rw [a.property, Array.from_val, hv]
  · intro j hj1 hj2
    obtain ⟨hjv, heq⟩ := hpost j hj1
    simpa [Array.from_val] using heq

/-! ## 2. Store Parametricity of `reserve_and_build` and `prove_masked_with_attempt` -/

theorem reserve_and_build_same_bool {H S T : Type}
    (digest : aspis_core.digest.Digest32 H)
    (stS : StateOnlyMaskNonceStore S) (stT : StateOnlyMaskNonceStore T)
    (self : StateOnlyAttemptSecrets) (hash : H)
    (binding : Array U8 32#usize) (context : StateOnlyHidingContext)
    (hnonce : context.mask_nonce = self.mask_nonce)
    (hfp1 : context.mask_layout_fingerprint =
      PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1)
    (hfp2 : context.layout_factor_fingerprint =
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1)
    (s s' : S) (t t' : T) (b : Bool)
    (hS : stS.reserve s context.statement_digest context.mask_nonce = ok (b, s'))
    (hT : stT.reserve t context.statement_digest context.mask_nonce = ok (b, t')) :
    StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
      digest stS self hash binding context s =
    storeResultMap (fun _ => s')
      (StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
        digest stT self hash binding context t) := by
  have hne : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
      context.mask_nonce self.mask_nonce = ok false := by
    rw [hnonce]
    simp [core.array.equality.PartialEqArray.ne, byte_array_eq]
  unfold StateOnlyAttemptSecrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest
  simp only [hne, hfp1, hfp2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hS, hT, storeResultMap, bind_ok, Aeneas.Std.uncurry]
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, Aeneas.Std.uncurry]
  | true =>
    simp only [↓reduceIte]
    repeat' (first
      | (apply effect_bind_congr; intro x)
      | (simp only [Aeneas.Std.uncurry, bind_ok, Std.bind_assoc])
      | split)

private theorem map_err_closure_eq {S T C : Type}
    (chk : prover.AttemptCheck C)
    (stS : StateOnlyMaskNonceStore S) (stT : StateOnlyMaskNonceStore T)
    {A : Type} (r : core.result.Result A StateOnlyMaskBuildError) :
    core.result.Result.map_err
      (prover.prove_masked_with_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
        PTOP.R2L.oracleDigest chk stS) r () =
    core.result.Result.map_err
      (prover.prove_masked_with_attempt.closure.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
        PTOP.R2L.oracleDigest chk stT) r () := by
  cases r <;> rfl

private theorem map_err_closure1_eq {S T C : Type}
    (chk : prover.AttemptCheck C)
    (stS : StateOnlyMaskNonceStore S) (stT : StateOnlyMaskNonceStore T)
    {A : Type} (r : core.result.Result A aspis_statement.pool_v1.pair_tree_hiding.PoolV1PairHidingLayoutErrorV1) :
    core.result.Result.map_err
      (prover.prove_masked_with_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1Error
        PTOP.R2L.oracleDigest chk stS) r () =
    core.result.Result.map_err
      (prover.prove_masked_with_attempt.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1Error
        PTOP.R2L.oracleDigest chk stT) r () := by
  cases r <;> rfl

private theorem map_err_closure5_eq {S T C : Type}
    (chk : prover.AttemptCheck C)
    (stS : StateOnlyMaskNonceStore S) (stT : StateOnlyMaskNonceStore T)
    {A : Type} (r : core.result.Result A aspis_core.r0.Error) :
    core.result.Result.map_err
      (prover.prove_masked_with_attempt.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorError
        PTOP.R2L.oracleDigest chk stS) r () =
    core.result.Result.map_err
      (prover.prove_masked_with_attempt.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorError
        PTOP.R2L.oracleDigest chk stT) r () := by
  cases r <;> rfl

/-- Map only the middle store component of a `prove_masked_with_attempt` result. -/
def attemptStoreMap {S T C R : Type} (f : T → S) (out : Result (R × T × C)) :
    Result (R × S × C) := do
  let (r, t, c) ← out
  ok (r, f t, c)

private theorem bind_attemptStoreMap {A S T C R : Type} (out : Result A) (s' : S)
    (f : A → Result (R × S × C)) (g : A → Result (R × T × C))
    (h : ∀ a, f a = attemptStoreMap (fun _ => s') (g a)) :
    (out >>= f) = attemptStoreMap (fun _ => s') (out >>= g) := by
  simp only [attemptStoreMap, bind_tc_eq, Std.bind_assoc]
  exact effect_bind_congr out f (fun a => Aeneas.Std.bind (g a) fun x => ok (x.1, s', x.2.2)) h

private theorem ok_attemptStoreMap {S T C R : Type} (r : R) (s' : S) (t : T) (c : C) :
    ok (r, s', c) = attemptStoreMap (fun _ => s') (ok (r, t, c)) := by
  simp [attemptStoreMap]

/-- **Full store parametricity of emitted `prover.prove_masked_with_attempt`**. -/
theorem prove_masked_with_attempt_same_bool {S T C : Type}
    (chk : prover.AttemptCheck C)
    (stS : StateOnlyMaskNonceStore S) (stT : StateOnlyMaskNonceStore T)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (compiled : I1.Compilation) (variant : transport.Variant) (H : Hash)
    (context : StateOnlyHidingContext) (binding : Array U8 32#usize)
    (attempt : StateOnlyAttemptSecrets) (check : C)
    (hnonce : context.mask_nonce = attempt.mask_nonce)
    (hfp1 : context.mask_layout_fingerprint =
      PINNED_POOL_V1_PAIR_FOREST_RELATION_FREE_MASK_FINGERPRINT_V1)
    (hfp2 : context.layout_factor_fingerprint =
      PINNED_POOL_V1_PAIR_FOREST_HIDING_LAYOUT_FACTOR_FINGERPRINT_V1)
    (s s' : S) (t t' : T) (b : Bool)
    (hS : stS.reserve s context.statement_digest context.mask_nonce = ok (b, s'))
    (hT : stT.reserve t context.statement_digest context.mask_nonce = ok (b, t')) :
    prover.prove_masked_with_attempt PTOP.R2L.oracleDigest chk stS pub compiled variant H
      context binding attempt s check =
    attemptStoreMap (fun _ => s')
      (prover.prove_masked_with_attempt PTOP.R2L.oracleDigest chk stT pub compiled variant H
        context binding attempt t check) := by
  unfold prover.prove_masked_with_attempt
  rw [reserve_and_build_same_bool PTOP.R2L.oracleDigest stS stT attempt H binding context
    hnonce hfp1 hfp2 s s' t t' b hS hT]
  unfold storeResultMap
  simp only [Std.bind_assoc, bind_ok, Aeneas.Std.uncurry]
  change (Aeneas.Std.bind _ _) = attemptStoreMap (fun _ => s') (Aeneas.Std.bind _ _)
  rw [← bind_tc_eq, ← bind_tc_eq]
  apply bind_attemptStoreMap; rintro ⟨r, t1⟩
  dsimp only [Aeneas.Std.uncurry]
  apply bind_attemptStoreMap; intro r1
  apply bind_attemptStoreMap; intro cf
  cases cf with
  | Break res => apply bind_attemptStoreMap; intro r_out; exact ok_attemptStoreMap _ _ _ _
  | Continue val =>
    rcases val with ⟨reserved, material⟩
    apply bind_attemptStoreMap; intro noised_c1
    apply bind_attemptStoreMap; rintro ⟨r2, noised_c11⟩
    dsimp only [Aeneas.Std.uncurry]
    rw [map_err_closure_eq chk stS stT r2]
    apply bind_attemptStoreMap; intro r3
    apply bind_attemptStoreMap; intro cf1
    cases cf1 with
    | Break res => apply bind_attemptStoreMap; intro r_out; exact ok_attemptStoreMap _ _ _ _
    | Continue val1 =>
      apply bind_attemptStoreMap; intro r4
      rw [map_err_closure1_eq chk stS stT r4]
      apply bind_attemptStoreMap; intro r5
      apply bind_attemptStoreMap; intro cf2
      cases cf2 with
      | Break res => apply bind_attemptStoreMap; intro r_out; exact ok_attemptStoreMap _ _ _ _
      | Continue val2 =>
        apply bind_attemptStoreMap; intro r6
        apply bind_attemptStoreMap; intro r7
        apply bind_attemptStoreMap; intro cf3
        cases cf3 with
        | Break res => apply bind_attemptStoreMap; intro r_out; exact ok_attemptStoreMap _ _ _ _
        | Continue val3 =>
          by_cases hd : alloc.vec.Vec.len val3 != 1024#usize
          · simp only [hd, ↓reduceIte]; exact ok_attemptStoreMap _ _ _ _
          · simp only [hd, Bool.false_eq_true, ↓reduceIte]
            have hdlen : val3.val.length = (1024#usize).val := by
              have heq : alloc.vec.Vec.len val3 = 1024#usize := by
                simpa only [bne_iff_ne, not_not] using hd
              simpa [alloc.vec.Vec.len] using congrArg UScalar.val heq
            rw [from_fn_closure2_eq_gen stS val3 hdlen chk,
                from_fn_closure2_eq_gen stT val3 hdlen chk]
            simp only [bind_ok]
            by_cases hg : alloc.vec.Vec.len val1.g != 1024#usize
            · simp only [hg, ↓reduceIte]; exact ok_attemptStoreMap _ _ _ _
            · simp only [hg, Bool.false_eq_true, ↓reduceIte]
              have hglen : val1.g.val.length = (1024#usize).val := by
                have heq : alloc.vec.Vec.len val1.g = 1024#usize := by
                  simpa only [bne_iff_ne, not_not] using hg
                simpa [alloc.vec.Vec.len] using congrArg UScalar.val heq
              by_cases hh1 : alloc.vec.Vec.len val1.h1_padding != 1024#usize
              · simp only [hh1, ↓reduceIte]; exact ok_attemptStoreMap _ _ _ _
              · simp only [hh1, Bool.false_eq_true, ↓reduceIte]
                have hh1len : val1.h1_padding.val.length = (1024#usize).val := by
                  have heq : alloc.vec.Vec.len val1.h1_padding = 1024#usize := by
                    simpa only [bne_iff_ne, not_not] using hh1
                  simpa [alloc.vec.Vec.len] using congrArg UScalar.val heq
                rw [from_fn_closure3_eq_gen stS val1.g hglen chk,
                    from_fn_closure3_eq_gen stT val1.g hglen chk,
                    from_fn_closure4_eq_gen stS val1.h1_padding hh1len chk,
                    from_fn_closure4_eq_gen stT val1.h1_padding hh1len chk]
                simp only [bind_ok]
                apply bind_attemptStoreMap; intro s_c1
                apply bind_attemptStoreMap; intro c1_bal
                apply bind_attemptStoreMap; intro s_mo
                apply bind_attemptStoreMap; intro mo_bal
                apply bind_attemptStoreMap; intro s_d
                apply bind_attemptStoreMap; intro q_d
                apply bind_attemptStoreMap; intro b_d
                apply bind_attemptStoreMap; intro s_g
                apply bind_attemptStoreMap; intro q_g
                apply bind_attemptStoreMap; intro b_g
                apply bind_attemptStoreMap; intro s_h1
                apply bind_attemptStoreMap; intro q_h1
                apply bind_attemptStoreMap; intro b_h1
                split
                · exact ok_attemptStoreMap _ _ _ _
                · split
                  · exact ok_attemptStoreMap _ _ _ _
                  · split
                    · split
                      · split
                        · apply bind_attemptStoreMap; intro r10
                          apply bind_attemptStoreMap; intro cf5
                          cases cf5 with
                          | Break res => apply bind_attemptStoreMap; intro r_out; exact ok_attemptStoreMap _ _ _ _
                          | Continue val5 =>
                            apply bind_attemptStoreMap; intro r11
                            apply bind_attemptStoreMap; intro cf6
                            cases cf6 with
                            | Break res => apply bind_attemptStoreMap; intro r_out; exact ok_attemptStoreMap _ _ _ _
                            | Continue val6 =>
                              apply bind_attemptStoreMap; intro r12
                              rw [map_err_closure5_eq chk stS stT r12]
                              apply bind_attemptStoreMap; intro r13
                              apply bind_attemptStoreMap; intro cf7
                              cases cf7 with
                              | Break res => apply bind_attemptStoreMap; intro r_out; exact ok_attemptStoreMap _ _ _ _
                              | Continue val7 =>
                                apply bind_attemptStoreMap; intro v
                                apply bind_attemptStoreMap; rintro ⟨r14, backend⟩
                                dsimp only [Aeneas.Std.uncurry]
                                apply bind_attemptStoreMap; intro r15
                                apply bind_attemptStoreMap; intro cf8
                                cases cf8 with
                                | Break res => apply bind_attemptStoreMap; intro r_out; exact ok_attemptStoreMap _ _ _ _
                                | Continue val8 =>
                                  apply bind_attemptStoreMap; intro v1
                                  apply bind_attemptStoreMap; intro o
                                  apply bind_attemptStoreMap; intro h1_tot
                                  split
                                  · apply bind_attemptStoreMap; rintro ⟨r16, check1⟩
                                    dsimp only [Aeneas.Std.uncurry]
                                    apply bind_attemptStoreMap; intro cf9
                                    cases cf9 with
                                    | Break res => apply bind_attemptStoreMap; intro r_out; exact ok_attemptStoreMap _ _ _ _
                                    | Continue val9 => exact ok_attemptStoreMap _ _ _ _
                                  · exact ok_attemptStoreMap _ _ _ _
                        · exact ok_attemptStoreMap _ _ _ _
                      · exact ok_attemptStoreMap _ _ _ _
                    · exact ok_attemptStoreMap _ _ _ _

/-- Store parametricity lifted through `compiled_timed_model_prefix` to
`prover.prove_masked_attempt_timed_with_digest`. -/
theorem prove_masked_attempt_timed_same_bool {S T C : Type}
    (chk : prover.AttemptCheck C)
    (stS : StateOnlyMaskNonceStore S) (stT : StateOnlyMaskNonceStore T)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (returned : I3.CompileReturn32 payment compiled)
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (nonce : State)
    (hnonce : attempt.mask_nonce = PTOP.R2L.sourceState nonce)
    (s s' : S) (t t' : T) (b : Bool) (check : C)
    (hS : stS.reserve s
      (PTOP.R2L.sourceState (answer H (ExtraFrame.statement
        (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)))
      (PTOP.R2L.sourceState nonce) = ok (b, s'))
    (hT : stT.reserve t
      (PTOP.R2L.sourceState (answer H (ExtraFrame.statement
        (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)))
      (PTOP.R2L.sourceState nonce) = ok (b, t')) :
    prover.prove_masked_attempt_timed_with_digest PTOP.R2L.oracleDigest stS chk
      (I3.publicOf32 payment compiled) compiled .S2 H attempt s check =
    attemptStoreMap (fun _ => s')
      (prover.prove_masked_attempt_timed_with_digest PTOP.R2L.oracleDigest stT chk
        (I3.publicOf32 payment compiled) compiled .S2 H attempt t check) := by
  rw [compiled_timed_model_prefix stS chk payment compiled platform returned H attempt nonce hnonce s check,
      compiled_timed_model_prefix stT chk payment compiled platform returned H attempt nonce hnonce t check]
  simp only [modelPreludeProgram, eval]
  have hdig : (H (ExtraFrame.statement (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes).address) =
      answer H (ExtraFrame.statement (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes) := rfl
  rw [hdig]
  exact prove_masked_with_attempt_same_bool chk stS stT
    (I3.publicOf32 payment compiled) compiled .S2 H _ _ attempt check
    hnonce.symm rfl rfl s s' t t' b hS hT

#print axioms prove_masked_with_attempt_same_bool
#print axioms prove_masked_attempt_timed_same_bool

end PTOP.R2L.FixStore
end
