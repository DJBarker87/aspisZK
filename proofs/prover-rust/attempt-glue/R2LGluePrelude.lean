import R2LGlueStageInterfaces
import R2LStages23
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis Classical
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PTOP.AspisPrivacyCertificate50P
open PVSim.Causal PVSim.Prelude
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Exits PTOP.R2L.Stages

/-! ## Stages 1–4 inter-stage reductions and early exits for `compiledSingleAttemptProgram`

This module discharges the Stage 1 → Stage 2 → Stage 3 → Stage 4 reduction of
`compiledSingleAttemptProgram` directly from the definitions of `modelPreludeProgram` and
`proveMaskedWithAttemptProgram`, plus the CPS-continuation strengthening of Stage 4's
`derivePrivateSaltsLoopProgram` (`stage4_salts_loop_cps_eq`). -/

/-- Stage 1 full CPS reduction (both `.1` oracle reads and `.2` result):
`compiledSingleAttemptProgram` emits the exact two prelude queries `[pf, bf]` and continues
with `proveMaskedWithAttemptProgram` at `(timedSourceContext digest nonce, binding)`. -/
theorem compiled_attempt_stage1_reduce {A S C : Type}
    (storeInst : StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (nonce : State)
    (store : S) (check : C)
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      S × C → Program Bytes State (Result A)) :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let pf := ExtraFrame.statement pub.pubBytes
    let digest := answer H pf
    let bf := ExtraFrame.precommit pub.pubBytes 2 digest nonce
    let binding := answer H bf
    let ctx := timedSourceContext (sourceState digest) (sourceState nonce)
    let kprog := proveMaskedWithAttemptProgram checkInst storeInst
      (I3.publicOf32 payment compiled) compiled .S2 H ctx (sourceState binding)
      attempt store check next
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).1 =
      reads H [pf, bf] ++ (eval H kprog).1 ∧
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).2 =
      (eval H kprog).2 := by
  dsimp only [compiledSingleAttemptProgram, modelPreludeProgram]
  simp only [eval, reads, answer, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    and_self]

/-- Stage 2 early exit (reservation or mask-stream exhaustion):
when `reserveAndBuildMaterialProgram` returns `(.Err e, store1)` after reads `r2`,
`compiledSingleAttemptProgram` emits `reads H [pf, bf] ++ r2` and returns `(.Err e', store1, check)`
where `e'` is the `prover.mask_error`-mapped error. -/
theorem compiled_attempt_stage2_err_exit {A S C : Type}
    (storeInst : StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (nonce : State)
    (store store1 : S) (check : C)
    (e : StateOnlyMaskBuildError) (e' : verifier.Error)
    (r2 : List (Bytes × State))
    (hres :
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let digest := answer H (ExtraFrame.statement pub.pubBytes)
      let binding := answer H (ExtraFrame.precommit pub.pubBytes 2 digest nonce)
      let ctx := timedSourceContext (sourceState digest) (sourceState nonce)
      ∀ (k : (core.result.Result (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial)
            StateOnlyMaskBuildError × S) → Program Bytes State (Result A)),
        (eval H (reserveAndBuildMaterialProgram storeInst H attempt (sourceState binding) ctx store k)).1 =
          r2 ++ (eval H (k (.Err e, store1))).1 ∧
        (eval H (reserveAndBuildMaterialProgram storeInst H attempt (sourceState binding) ctx store k)).2 =
          (eval H (k (.Err e, store1))).2)
    (hmap : core.result.Result.map_err
      P.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
      (.Err e : core.result.Result (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial)
        StateOnlyMaskBuildError)
      prover.mask_error = ok (.Err e'))
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      S × C → Program Bytes State (Result A)) :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let pf := ExtraFrame.statement pub.pubBytes
    let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) nonce
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).1 =
      reads H [pf, bf] ++ r2 ++ (eval H (next (.Err e', store1, check))).1 ∧
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).2 =
      (eval H (next (.Err e', store1, check))).2 := by
  have h1 := compiled_attempt_stage1_reduce storeInst checkInst payment compiled H
    attempt nonce store check next
  dsimp only at h1 hres ⊢
  rw [h1.1, h1.2]
  unfold proveMaskedWithAttemptProgram
  rw [(hres _).1, (hres _).2, hmap, result_program_ok, List.append_assoc]
  exact ⟨rfl, rfl⟩

/-- Stage 4 CPS-continuation strengthening of `stage4_salts_loop_queries_eq`:
for any continuation `next`, `derivePrivateSaltsLoopProgram` emits the exact `saltsCode` queries
prepended to `(eval H (next (.Ok finalSalts))).1` and evaluates to `(eval H (next (.Ok finalSalts))).2`
with `finalSalts.val.length = salts.val.length + n`. -/
theorem stage4_salts_loop_cps_eq {A : Type} (_platform : I1.PlatformWord64) (H : Hash)
    (reserved : ReservedStateOnlyAttemptSecrets) (ctx : Context)
    (tag : U8) (seed : State)
    (hbind : reserved.precommit_binding = sourceState ctx.binding)
    (hnonce : reserved.mask_nonce = sourceState ctx.nonce)
    (hval : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context reserved
      (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)) = ok (.Ok ()))
    (hseed : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      reserved.leaf_salt_seed = ok (Array.to_slice (sourceState seed))) :
    ∀ (n : Nat) (index : Usize) (salts : alloc.vec.Vec (Array U8 32#usize))
      (next : core.result.Result (alloc.vec.Vec (Array U8 32#usize)) verifier.Error →
        Program Bytes State (Result A)),
      index.val + n ≤ 2 ^ 18 →
      salts.val.length + n ≤ 2 ^ 18 →
      ∃ finalSalts : alloc.vec.Vec (Array U8 32#usize),
        finalSalts.val.length = salts.val.length + n ∧
        (eval H (derivePrivateSaltsLoopProgram reserved
          (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
          tag n index (.Ok salts) next)).1 =
          (eval H (saltsCode ctx seed (sourceByte tag) (List.range' index.val n))).1 ++
            (eval H (next (.Ok finalSalts))).1 ∧
        (eval H (derivePrivateSaltsLoopProgram reserved
          (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
          tag n index (.Ok salts) next)).2 =
          (eval H (next (.Ok finalSalts))).2 := by
  intro n
  induction n with
  | zero =>
    intro index salts next _ _
    exact ⟨salts, by omega, by simp [derivePrivateSaltsLoopProgram, saltsCode, eval], rfl⟩
  | succ m ih =>
    intro index salts next hidx hlen
    have hcast : (UScalar.cast .U32 index).val = index.val := by
      simp only [UScalar.cast, UScalar.val, UScalarTy.numBits, BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by change index.val < 2 ^ 32; omega)
    have hpush : ∃ salts1, alloc.vec.Vec.push salts
        (sourceState (answer H (saltFrame H ctx seed (sourceByte tag) (UScalar.cast .U32 index).val))) =
        ok salts1 ∧ salts1.val.length = salts.val.length + 1 := by
      have hlt : salts.val.length < Usize.max := by
        have hm := PlatformWord.usize_max_ge
        omega
      obtain ⟨salts1, h1, hval1⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec salts _ hlt)
      exact ⟨salts1, h1, by simp [hval1]⟩
    obtain ⟨salts1, hpush_eq, hlen1⟩ := hpush
    have hstep : (Std.Usize.wrapping_add index 1#usize).val = index.val + 1 :=
      PlatformWord.usize_wrapping_add_one index (by omega)
    have hleaf_eval : ∀ (k : core.result.Result (Array U8 32#usize) StateOnlyMaskBuildError →
        Program Bytes State (Result A)),
        (eval H (leafSaltProgram reserved
          (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
          tag (UScalar.cast .U32 index) k)).1 =
          reads H [bindingFrame ctx, saltFrame H ctx seed (sourceByte tag) (UScalar.cast .U32 index).val] ++
            (eval H (k (.Ok (sourceState
              (answer H (saltFrame H ctx seed (sourceByte tag) (UScalar.cast .U32 index).val)))))).1 ∧
        (eval H (leafSaltProgram reserved
          (timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce))
          tag (UScalar.cast .U32 index) k)).2 =
          (eval H (k (.Ok (sourceState
            (answer H (saltFrame H ctx seed (sourceByte tag) (UScalar.cast .U32 index).val)))))).2 := by
      intro k
      unfold leafSaltProgram privateBindingProgram
      rw [hval, result_program_ok, context_encode_source, result_program_ok, hbind, hnonce]
      rw [source_private_binding_address ctx.binding ctx.digest ctx.nonce]
      simp only [eval, hseed, result_program_ok]
      rw [source_leaf_salt_address
        (H (ExtraFrame.attemptBinding ctx.binding ctx.digest ctx.nonce).address)
        ctx.nonce tag (UScalar.cast .U32 index) seed]
      exact ⟨rfl, rfl⟩
    obtain ⟨finalSalts, hflen, hrec1, hrec2⟩ :=
      ih (Std.Usize.wrapping_add index 1#usize) salts1 next (by omega) (by omega)
    refine ⟨finalSalts, by omega, ?_, ?_⟩
    · unfold derivePrivateSaltsLoopProgram derivePrivateSaltStepProgram
      rw [(hleaf_eval _).1]
      simp only [core.result.Result.map_err, result_program_ok, hpush_eq]
      rw [hrec1, hstep, hcast, saltsCode_eval, saltsCode_eval]
      simp [List.range'_succ, reads, List.append_assoc]
    · unfold derivePrivateSaltsLoopProgram derivePrivateSaltStepProgram
      rw [(hleaf_eval _).2]
      simp only [core.result.Result.map_err, result_program_ok, hpush_eq]
      exact hrec2

/-- Stage 1–4 full success handoff bundle for reducing `compiledSingleAttemptProgram` directly to
`buildWithMaterialProgram` with the exact Stage 1 + Stage 2 + Stage 3 + Stage 4 query trace. -/
structure Stage1To4SuccessWitness {S : Type}
    (storeInst : StateOnlyMaskNonceStore S)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (nonce : State) (store : S) where
  store1 : S
  reserved : ReservedStateOnlyAttemptSecrets
  material : StateOnlyMaskMaterial
  r2 : List (Bytes × State)
  hreserve :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let digest := answer H (ExtraFrame.statement pub.pubBytes)
    let binding := answer H (ExtraFrame.precommit pub.pubBytes 2 digest nonce)
    let ctx := timedSourceContext (sourceState digest) (sourceState nonce)
    ∀ {A : Type} (k : (core.result.Result (ReservedStateOnlyAttemptSecrets × StateOnlyMaskMaterial)
          StateOnlyMaskBuildError × S) → Program Bytes State (Result A)),
      (eval H (reserveAndBuildMaterialProgram storeInst H attempt (sourceState binding) ctx store k)).1 =
        r2 ++ (eval H (k (.Ok (reserved, material), store1))).1 ∧
      (eval H (reserveAndBuildMaterialProgram storeInst H attempt (sourceState binding) ctx store k)).2 =
        (eval H (k (.Ok (reserved, material), store1))).2
  noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation
  hclone : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone
    compiled.semantic_c1 = ok noised_c1
  val1 : AppliedStateOnlyMasks
  noised_c1' : aspis_statement.state_only_trace.StateOnlyTraceFoundation
  happly : apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (.Ok val1, noised_c1')
  active_masks : Array U16 64#usize
  hmasks : aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 =
    ok (.Ok active_masks)
  d_vec : alloc.vec.Vec aspis_core.field.QM31
  r3 : List (Bytes × State)
  hd_prog :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let digest := answer H (ExtraFrame.statement pub.pubBytes)
    let ctx := timedSourceContext (sourceState digest) (sourceState nonce)
    ∀ {A : Type} (k : core.result.Result (alloc.vec.Vec aspis_core.field.QM31)
          StateOnlyMaskBuildError → Program Bytes State (Result A)),
      (eval H (zeroFactorDWithDigestProgram H reserved ctx k)).1 =
        r3 ++ (eval H (k (.Ok d_vec))).1 ∧
      (eval H (zeroFactorDWithDigestProgram H reserved ctx k)).2 =
        (eval H (k (.Ok d_vec))).2
  d_arr : Array aspis_core.field.QM31 1024#usize
  hd_len : alloc.vec.Vec.len d_vec = 1024#usize
  hd_fn : ∀ {C : Type} (AttemptCheckInst : prover.AttemptCheck C),
    core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_2.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        oracleDigest AttemptCheckInst storeInst) d_vec = ok d_arr
  hg_len : alloc.vec.Vec.len val1.g = 1024#usize
  hh1_len : alloc.vec.Vec.len val1.h1_padding = 1024#usize
  g_arr : Array aspis_core.field.QM31 1024#usize
  h1_pad_arr : Array aspis_core.field.QM31 1024#usize
  hg_fn : ∀ {C : Type} (AttemptCheckInst : prover.AttemptCheck C),
    core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_3.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        oracleDigest AttemptCheckInst storeInst) val1.g = ok g_arr
  hh1_fn : ∀ {C : Type} (AttemptCheckInst : prover.AttemptCheck C),
    core.array.from_fn 1024#usize
      (prover.prove_masked_with_attempt.closure_4.Insts.CoreOpsFunctionFnMutTupleUsizeQM31
        oracleDigest AttemptCheckInst storeInst) val1.h1_padding = ok h1_pad_arr
  hc1_bal : prover.count_inactive_balanced (Array.to_slice noised_c1'.c1) active_masks = ok 16#usize
  hmask_bal : prover.count_inactive_balanced (Array.to_slice val1.mask_only_c1) active_masks = ok 10#usize
  hd_bal : prover.inactive_sum_k (Array.to_slice d_arr) active_masks = ok aspis_core.field.QM31.ZERO
  hg_bal : prover.inactive_sum_k (Array.to_slice g_arr) active_masks = ok aspis_core.field.QM31.ZERO
  hh1_bal : prover.inactive_sum_k (Array.to_slice h1_pad_arr) active_masks = ok aspis_core.field.QM31.ZERO
  hq_zero_eq : aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
    aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO = ok true
  c1_salts : host_commitment.PrivateSalts
  c2_salts : host_commitment.PrivateSalts
  r4_c1 : List (Bytes × State)
  r4_c2 : List (Bytes × State)
  hc1_salts :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let digest := answer H (ExtraFrame.statement pub.pubBytes)
    let ctx := timedSourceContext (sourceState digest) (sourceState nonce)
    ∀ {A : Type} (k : core.result.Result host_commitment.PrivateSalts verifier.Error →
          Program Bytes State (Result A)),
      (eval H (derivePrivateSaltsProgram reserved ctx aspis_core.r0.merkle.C1_TAG k)).1 =
        r4_c1 ++ (eval H (k (.Ok c1_salts))).1 ∧
      (eval H (derivePrivateSaltsProgram reserved ctx aspis_core.r0.merkle.C1_TAG k)).2 =
        (eval H (k (.Ok c1_salts))).2
  hc2_salts :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let digest := answer H (ExtraFrame.statement pub.pubBytes)
    let ctx := timedSourceContext (sourceState digest) (sourceState nonce)
    ∀ {A : Type} (k : core.result.Result host_commitment.PrivateSalts verifier.Error →
          Program Bytes State (Result A)),
      (eval H (derivePrivateSaltsProgram reserved ctx aspis_core.r0.merkle.C2_TAG k)).1 =
        r4_c2 ++ (eval H (k (.Ok c2_salts))).1 ∧
      (eval H (derivePrivateSaltsProgram reserved ctx aspis_core.r0.merkle.C2_TAG k)).2 =
        (eval H (k (.Ok c2_salts))).2
  domain : host_commitment.EncodingDomain
  hdom : host_commitment.EncodingDomain.new = ok (.Ok domain)
  messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)
  hmsgs : alloc.vec.from_elem
    (core.clone.CloneArray 1024#usize aspis_core.field.wide_exact.WideExact.Insts.CoreCloneClone)
    (Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO) 29#usize = ok messages0

/-- Full Stages 1–4 reduction of `compiledSingleAttemptProgram`:
reduces `compiledSingleAttemptProgram` directly to `buildWithMaterialProgram` (followed by
`h1_total_balanced` and `proveFromSemanticsProgram`), accumulating the exact Stage 1–4 query
prefix `reads H [pf, bf] ++ w.r2 ++ w.r3 ++ w.r4_c1 ++ w.r4_c2`. -/
theorem compiled_attempt_stage1_to_4_reduce {A S C : Type}
    (storeInst : StateOnlyMaskNonceStore S)
    (checkInst : prover.AttemptCheck C)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (nonce : State)
    (store : S) (check : C)
    (w : Stage1To4SuccessWitness storeInst payment compiled H attempt nonce store)
    (next : (core.result.Result ((alloc.vec.Vec U8) × prover.MaskedFixtureAudit) verifier.Error) ×
      S × C → Program Bytes State (Result A)) :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let pf := ExtraFrame.statement pub.pubBytes
    let digest := answer H pf
    let bf := ExtraFrame.precommit pub.pubBytes 2 digest nonce
    let ctx := timedSourceContext (sourceState digest) (sourceState nonce)
    let backend0 : prover.Backend Hash :=
      { hash := H, variant := .S2, domain := w.domain, messages := w.messages0,
        c1 := none, c2 := none, c1_salts := some w.c1_salts, c2_salts := some w.c2_salts }
    let buildCont : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
        prover.Backend Hash → Program Bytes State (Result A) :=
      fun p14 =>
        resultProgram
          (core.result.Result.map_err
            P.Insts.CoreOpsFunctionFnOnceTupleErrorError p14.1 prover.semantic_error) fun r15 =>
        match r15 with
        | .Err e => next (.Err e, w.store1, check)
        | .Ok val8 =>
          resultProgram (Array.index_usize val8.columns 26#usize) fun v1 =>
          resultProgram
            (aspis_statement.state_only_semantic.state_only_copy_helper_sum
              (alloc.vec.Vec.deref v1)) fun o =>
          resultProgram (prover.is_some_zero o) fun h1_total_balanced =>
          if h1_total_balanced then
            proveFromSemanticsProgram checkInst H .S2 p14.2 val8
              (w.reserved, ctx) check fun p16 =>
            match p16.1 with
            | .Err e => next (.Err e, w.store1, p16.2)
            | .Ok val9 =>
              next (.Ok (val9,
                { c1_columns_inactive_balanced := 16#usize,
                  mask_only_columns_inactive_balanced := 10#usize,
                  d_inactive_balanced := true,
                  g_inactive_balanced := true,
                  h1_padding_inactive_balanced := true,
                  h1_total_balanced }), w.store1, p16.2)
          else
            next (.Err verifier.Error.Semantic, w.store1, check)
    let bprog := buildWithMaterialProgram (I3.publicOf32 payment compiled) compiled
      w.noised_c1' w.val1.mask_only_c1 w.d_arr w.g_arr w.h1_pad_arr backend0 H .S2 buildCont
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).1 =
      reads H [pf, bf] ++ w.r2 ++ w.r3 ++ w.r4_c1 ++ w.r4_c2 ++ (eval H bprog).1 ∧
    (eval H (compiledSingleAttemptProgram storeInst checkInst payment compiled H
      attempt nonce store check next)).2 =
      (eval H bprog).2 := by
  have h1 := compiled_attempt_stage1_reduce storeInst checkInst payment compiled H
    attempt nonce store check next
  dsimp only at h1 ⊢
  rw [h1.1, h1.2]
  unfold proveMaskedWithAttemptProgram
  rw [(w.hreserve _).1, (w.hreserve _).2]
  simp only [core.result.Result.map_err, result_program_ok]
  rw [w.hclone, result_program_ok, w.happly, result_program_ok]
  simp only [core.result.Result.map_err, result_program_ok]
  rw [w.hmasks, result_program_ok]
  simp only [core.result.Result.map_err, result_program_ok]
  rw [(w.hd_prog _).1, (w.hd_prog _).2]
  simp only [core.result.Result.map_err, result_program_ok]
  rw [w.hd_len]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [w.hd_fn checkInst, result_program_ok]
  rw [w.hg_len, w.hh1_len]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [w.hg_fn checkInst, result_program_ok, w.hh1_fn checkInst, result_program_ok]
  rw [w.hc1_bal, result_program_ok, w.hmask_bal, result_program_ok]
  rw [w.hd_bal, result_program_ok, w.hq_zero_eq, result_program_ok]
  rw [w.hg_bal, result_program_ok, w.hq_zero_eq, result_program_ok]
  rw [w.hh1_bal, result_program_ok, w.hq_zero_eq, result_program_ok]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [(w.hc1_salts _).1, (w.hc1_salts _).2]
  dsimp only
  rw [(w.hc2_salts _).1, (w.hc2_salts _).2]
  dsimp only
  rw [w.hdom, result_program_ok]
  dsimp only
  rw [result_program_ok]
  dsimp only
  rw [w.hmsgs, result_program_ok]
  simp only [List.append_assoc]
  exact ⟨rfl, rfl⟩

#print axioms compiled_attempt_stage1_reduce
#print axioms compiled_attempt_stage2_err_exit
#print axioms stage4_salts_loop_cps_eq
#print axioms compiled_attempt_stage1_to_4_reduce

end PTOP.R2L.Glue
end
