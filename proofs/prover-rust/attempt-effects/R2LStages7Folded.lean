import R2LStages6
import Pin3FoldTarget
import Pin3RedoCompose
import Pin3RedoHonest
import Pin3RedoPointClaims
import Pin3RedoPolyOps
import Pin3RedoRoundPoly

noncomputable section
namespace PTOP.R2L.Stages
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin PVSim.ConsumerBridge PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.Exits
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

/-! ## Part 1: Wiring `Pin3Fold.prove_sumcheck_folded_complete` with the five `Pin3Redo` contracts -/

/-- Completeness of `host_sumcheck.prove_sumcheck_folded` instantiated with the five `Pin3Redo`
contracts (`Pin3RedoPolyOps.poly_ops_spec`, `Pin3RedoPointClaims.point_claims_spec`,
`Pin3RedoRoundPoly.round_poly_spec`, `Pin3RedoHonest.folded_sumcheck_honest_of_trace`, and
`Pin3Fold.ComposeSpec` for `Pin3Redo.hostEvalCompose`). -/
theorem prove_sumcheck_folded_complete_with_redo
    {H F : Type}
    (digest : aspis_core.digest.Digest32 H)
    (inst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (platform : I1.PlatformWord64)
    (sp : I3.DigestPublic)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (coefficients : Array aspis_core.field.QM31 1024#usize)
    (hcompose : Pin3Fold.ComposeSpec inst (Pin3Redo.hostEvalCompose sp c eta coefficients))
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : Pin3Fold.ColumnShape columns)
    (ccols : ∀ l < 29, ∀ x ∈ (columns.val[l]!).val, Pin3Fold.CanonQM31 x)
    (transcript : r1_wire.SemanticTranscript H)
    (output : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (cclaim : Pin3Fold.CanonQM31 initial_claim)
    (compose : F)
    (eclaim : Pin3Fold.absQM31 initial_claim =
      (Pin3Redo.hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 0 +
      (Pin3Redo.hostRoundPoly sp columns c eta coefficients (fun _ => 0) 0).eval 1)
    (hsem_canon : ∀ (t t' : r1_wire.SemanticTranscript H) (tag : U8) (wire : Slice U8)
      (chal : aspis_core.field.QM31),
      r1_wire.SemanticTranscript.semantic digest t tag wire = ok (.Ok chal, t') →
      Pin3Fold.CanonQM31 chal)
    (htrace : Pin3Redo.FinishRoundTrace digest
      (Pin3Redo.hostRoundPoly sp columns c eta coefficients) 10 0#u32 transcript output
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) (fun _ => 0)) :
    ∃ pointF runningF transcriptF outputF,
      host_sumcheck.prove_sumcheck_folded digest inst transcript output initial_claim columns
        compose = ok (.Ok (pointF, runningF), transcriptF, outputF) ∧
      (∀ q ∈ pointF.val, Pin3Fold.CanonQM31 q) ∧
      Pin3Fold.CanonQM31 runningF ∧
      ∃ base : Nat → Pin3Fold.QM31Exact,
        (∀ i (hi : i < 10),
          (if i < 9 then base i else Pin3Fold.absQM31 (pointF.val[9]'(by rw [pointF.property]; decide))) =
          Pin3Fold.absQM31 (pointF.val[i]'(by rw [pointF.property]; exact hi))) ∧
        Pin3Fold.absQM31 runningF =
          (Pin3Redo.hostRoundPoly sp columns c eta coefficients base 9).eval
            (Pin3Fold.absQM31 (pointF.val[9]'(by rw [pointF.property]; decide))) := by
  obtain ⟨pointF, runningF, transcriptF, outputF, hres, cpts, crun, base, hbase, heval⟩ :=
    Pin3Fold.prove_sumcheck_folded_complete digest inst
      (Pin3Redo.hostEvalCompose sp c eta coefficients)
      hcompose
      (Pin3Redo.poly_ops_spec platform)
      columns hcols ccols
      (Pin3Redo.point_claims_spec platform columns hcols ccols)
      (Pin3Redo.hostRoundPoly sp columns c eta coefficients)
      (Pin3Redo.round_poly_spec sp columns c eta coefficients)
      transcript output initial_claim cclaim compose eclaim
      (Pin3Redo.folded_sumcheck_honest_of_trace digest
        (Pin3Redo.hostRoundPoly sp columns c eta coefficients) hsem_canon
        10 0#u32 transcript output (Array.repeat 10#usize aspis_core.field.QM31.ZERO)
        (fun _ => 0) (by decide) htrace)
  have hlen : pointF.val.length = 10 := pointF.property
  have hget : ∀ (k : Nat) (hk : k < 10),
      @getElem! (List aspis_core.field.QM31) ℕ aspis_core.field.QM31 _ _
        Pin3Fold.instInhabitedQM31_pin3FoldTarget pointF.val k =
        pointF.val[k]'(by omega) := by
    intro k hk
    simp only [getElem!_def, List.getElem?_eq_getElem (by omega : k < pointF.val.length),
      Option.getD_some]
  refine ⟨pointF, runningF, transcriptF, outputF, hres, cpts, crun, base, ?_, ?_⟩
  · intro i hi
    have h := hbase i hi
    rw [hget 9 (by decide), hget i hi] at h
    exact h
  · rw [hget 9 (by decide)] at heval
    exact heval

/-! ## Part 2: Single-row semantic & circle-point query equality -/

/-- Helper: `semanticSampleBlockProgram` at matching `row = next_row` with valid `parse_record`
reduces directly to `stage6_7_semantic_row_queries_eq`. -/
theorem stage7_sample_block_queries_eq {A : Type} (H : Hash) (x : Public)
    (s : State) (row : U8) (tag : Fin 256) (p : Bytes) (framed : Slice U8)
    (hparse : ∃ parsed, r1_wire.parse_record row framed = ok (.Ok parsed))
    (hframed : framed.val.map sourceByte = framed4 tag p)
    (next : (core.result.Result (Array U8 32#usize) r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    let z := rowAnswers4 x H s row.val tag p
    (eval H (semanticSampleBlockProgram
      { state := sourceState s, hash := H, next_row := row } row framed next)).1 =
      (eval H (rowCode4 x s row.val tag p)).1 ++
        (eval H (next (.Ok (sourceState z.squeezed),
          { state := sourceState z.advanced, hash := H,
            next_row := U8.wrapping_add row 1#u8 }))).1 := by
  obtain ⟨parsed, hparse⟩ := hparse
  unfold semanticSampleBlockProgram
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hparse, result_program_ok]
  exact stage6_7_semantic_row_queries_eq H x s row tag p framed hframed next

/-- Helper: `semanticTranscriptSemanticProgram` for `row ≤ 24` emits the exact 3 duplex oracle
queries of `rowCode4` and returns the sampled QM31 challenge. -/
theorem stage7_semantic_row_queries_eq {A : Type} (H : Hash) (x : Public)
    (s : State) (row : U8) (hrow : row.val ≤ 24) (tag : Fin 256) (p : Bytes) (framed : Slice U8)
    (hparse : ∃ parsed, r1_wire.parse_record row framed = ok (.Ok parsed))
    (hframed : framed.val.map sourceByte = framed4 tag p)
    (chal : aspis_core.field.QM31)
    (hsample : sampler.qm31_sample
      (sourceState (rowAnswers4 x H s row.val tag p).squeezed) = ok chal)
    (next : (core.result.Result aspis_core.field.QM31 r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    let z := rowAnswers4 x H s row.val tag p
    (eval H (semanticTranscriptSemanticProgram
      { state := sourceState s, hash := H, next_row := row } row framed next)).1 =
      (eval H (rowCode4 x s row.val tag p)).1 ++
        (eval H (next (.Ok chal,
          { state := sourceState z.advanced, hash := H,
            next_row := U8.wrapping_add row 1#u8 }))).1 := by
  have hngt : ¬(row > 24#u8) := by
    change ¬(24 < row.val); omega
  unfold semanticTranscriptSemanticProgram
  simp only [hngt, ↓reduceIte]
  rw [stage7_sample_block_queries_eq H x s row tag p framed hparse hframed]
  simp only [hsample, result_program_ok]

/-- Helper: `challengeReferenceCirclePointProgram` for row 25 emits the exact 3 duplex oracle
queries of `rowCode4` and returns the sampled `SecureCirclePoint`. -/
theorem stage7_circle_row25_queries_eq {A : Type} (H : Hash) (x : Public)
    (s : State) (tag : Fin 256) (p : Bytes) (framed : Slice U8)
    (hparse : ∃ parsed, r1_wire.parse_record 25#u8 framed = ok (.Ok parsed))
    (hframed : framed.val.map sourceByte = framed4 tag p)
    (scp : aspis_core.circle.SecureCirclePoint)
    (hsample : sampler.circle_sample
      (sourceState (rowAnswers4 x H s 25 tag p).squeezed)
      aspis_core.r0_transcript.CircleRow.First = ok scp)
    (next : (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    let z := rowAnswers4 x H s 25 tag p
    (eval H (challengeReferenceCirclePointProgram
      { state := sourceState s, hash := H, next_row := 25#u8 } 25#u8 framed next)).1 =
      (eval H (rowCode4 x s 25 tag p)).1 ++
        (eval H (next (.Ok scp,
          { state := sourceState z.advanced, hash := H, next_row := 26#u8 }))).1 := by
  unfold challengeReferenceCirclePointProgram
  simp only [↓reduceIte]
  rw [stage7_sample_block_queries_eq H x s 25#u8 tag p framed hparse hframed]
  have h25 : (25#u8).val = 25 := rfl
  simp only [h25, hsample, result_program_ok]
  rfl

/-- Helper: `challengeReferenceCirclePointProgram` for row 26 emits the exact 3 duplex oracle
queries of `rowCode4` and returns the sampled `SecureCirclePoint`. -/
theorem stage7_circle_row26_queries_eq {A : Type} (H : Hash) (x : Public)
    (s : State) (tag : Fin 256) (p : Bytes) (framed : Slice U8)
    (hparse : ∃ parsed, r1_wire.parse_record 26#u8 framed = ok (.Ok parsed))
    (hframed : framed.val.map sourceByte = framed4 tag p)
    (scp : aspis_core.circle.SecureCirclePoint)
    (hsample : sampler.circle_sample
      (sourceState (rowAnswers4 x H s 26 tag p).squeezed)
      aspis_core.r0_transcript.CircleRow.Second = ok scp)
    (next : (core.result.Result aspis_core.circle.SecureCirclePoint r1_wire.Error) ×
      r1_wire.SemanticTranscript Hash → Program Bytes State (Result A)) :
    let z := rowAnswers4 x H s 26 tag p
    (eval H (challengeReferenceCirclePointProgram
      { state := sourceState s, hash := H, next_row := 26#u8 } 26#u8 framed next)).1 =
      (eval H (rowCode4 x s 26 tag p)).1 ++
        (eval H (next (.Ok scp,
          { state := sourceState z.advanced, hash := H, next_row := 27#u8 }))).1 := by
  unfold challengeReferenceCirclePointProgram
  have hne : (26#u8 = 25#u8) = False := by decide
  simp only [hne, ↓reduceIte]
  rw [stage7_sample_block_queries_eq H x s 26#u8 tag p framed hparse hframed]
  have h26 : (26#u8).val = 26 := rfl
  simp only [h26, hsample, result_program_ok]
  rfl

/-! ## Part 3: Whole Stage 7 folded sumcheck (rows 15..24) + rows 25..26 -/

private theorem u8_wrap_add_val (a b : U8) (h : a.val + b.val < 256) :
    (U8.wrapping_add a b).val = a.val + b.val := by
  simp [U8.wrapping_add_val_eq, U8.size, U8.numBits]
  omega

private theorem u8_cast_u32_val (r : U32) (hr : r.val < 256) :
    (UScalar.cast .U8 r : U8).val = r.val := by
  have h : (UScalar.cast .U8 r : U8).val = r.val % 256 := by
    simp [UScalar.cast_val_eq, U8.size, U8.numBits]
  rw [h, Nat.mod_eq_of_lt hr]

private theorem stage7_row_val (round : U32) (hr : round.val < 10) :
    (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val = 15 + round.val := by
  have hcast := u8_cast_u32_val round (by omega)
  have h15 : (15#u8).val = 15 := rfl
  rw [u8_wrap_add_val 15#u8 (UScalar.cast .U8 round) (by omega), h15, hcast]

private theorem stage7_row_succ (round : U32) (hr : round.val < 10) :
    U8.wrapping_add (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)) 1#u8 =
      U8.wrapping_add 15#u8 (UScalar.cast .U8 (U32.wrapping_add round 1#u32)) := by
  apply UScalar.eq_of_val_eq
  have hnxt : (U32.wrapping_add round 1#u32).val = round.val + 1 := by
    simp [U32.wrapping_add_val_eq, U32.size, U32.numBits]; omega
  have hr1 := stage7_row_val round hr
  have hcast2 := u8_cast_u32_val (U32.wrapping_add round 1#u32) (by omega)
  have h15 : (15#u8).val = 15 := rfl
  have h1 : (1#u8).val = 1 := rfl
  rw [u8_wrap_add_val _ 1#u8 (by omega), hr1, h1,
      u8_wrap_add_val 15#u8 _ (by omega), h15, hcast2, hnxt]
  omega

private theorem rowCode4_eq_stepCode3_reads' (x : Public) (H : Hash) (s : State)
    (row : Nat) (tag : Fin 256) (p : Bytes) :
    (eval H (rowCode4 x s row tag p)).1 = (eval H (stepCode3 x s row tag p)).1 := by
  rw [rowCode4_eval, stepCode3_eval]
  rfl

private theorem rowAnswers4_advanced_eq_step_state' (x : Public) (H : Hash) (s : State)
    (row : Nat) (tag : Fin 256) (p : Bytes) :
    (rowAnswers4 x H s row tag p).advanced = (Semantic.step x H s row tag p).state := rfl

private theorem rowsCode3_eval_add (H : Hash) (x : Public) (payload : Nat → Fin 256 × Bytes) :
    ∀ (m n r : Nat) (s : State),
      (eval H (rowsCode3 x payload r (m + n) s)).1 =
        (eval H (rowsCode3 x payload r m s)).1 ++
          (eval H (rowsCode3 x payload (r + m) n (Semantic.rows x H payload r m s).state)).1 ∧
      (Semantic.rows x H payload r (m + n) s).state =
        (Semantic.rows x H payload (r + m) n (Semantic.rows x H payload r m s).state).state := by
  intro m
  induction m with
  | zero =>
    intro n r s
    simp [rowsCode3, Semantic.rows, eval]
  | succ m ih =>
    intro n r s
    have h1 := ih n (r + 1) (Semantic.step x H s r (payload r).1 (payload r).2).state
    rw [show m + 1 + n = (m + n) + 1 by omega]
    simp only [rowsCode3, Semantic.rows, eval_bind, stepCode3_eval, eval, List.append_assoc,
      List.nil_append, show r + (m + 1) = (r + 1) + m by omega]
    exact ⟨by rw [h1.1, List.append_assoc, List.append_nil], h1.2⟩

/-- Inductive per-round execution witness for `proveSumcheckFoldedLoopProgram` over `n` rounds
(`round + n = 10`) tying each round's framed record to the model's `payload (15 + round)`. -/
def FoldedLoopModelTrace {F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (H : Hash) (x : Public) (payload : Nat → Fin 256 × Bytes)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) :
    Nat → State → alloc.vec.Vec U8 → F → host_sumcheck.Folded →
      Array aspis_core.field.QM31 10#usize → aspis_core.field.QM31 → U32 →
      (Array aspis_core.field.QM31 10#usize → aspis_core.field.QM31 →
        alloc.vec.Vec U8 → F → Prop) → Prop
  | 0, _, output, compose, _, point, running, _, post =>
      ∃ (val : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
        (val1 : aspis_core.field.QM31) (compose1 : F),
        host_semantic.point_claims columns point = ok (.Ok val) ∧
        fnInst.call_mut compose (val, point) = ok (.Ok val1, compose1) ∧
        core.cmp.PartialEq.ne.trait_default
          aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 val1 running = ok false ∧
        post point running output compose1
  | n + 1, s, output, compose, tables, point, running, round, post =>
      let row := U8.wrapping_add 15#u8 (UScalar.cast .U8 round)
      let z := rowAnswers4 x H s row.val (payload row.val).1 (payload row.val).2
      ∃ (vals : Array aspis_core.field.QM31 28#usize)
        (point1 : Array aspis_core.field.QM31 10#usize) (compose1 : F)
        (poly : Array aspis_core.field.QM31 28#usize) (q : aspis_core.field.QM31)
        (wide : Array aspis_core.field.wide_exact.WideExact 28#usize)
        (enc : alloc.vec.Vec U8) (rec : alloc.vec.Vec U8)
        (chal : aspis_core.field.QM31) (point2 : Array aspis_core.field.QM31 10#usize)
        (output1 : alloc.vec.Vec U8) (q1 q2 : aspis_core.field.QM31)
        (tables1 : host_sumcheck.Folded),
        host_sumcheck.folded_round_values fnInst tables columns point round compose =
          ok (.Ok vals, point1, compose1) ∧
        host_sumcheck.interpolate vals = ok poly ∧
        aspis_core.state_only_sumcheck.state_only_boundary_sum poly = ok q ∧
        core.cmp.PartialEq.ne.trait_default
          aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31 q running = ok false ∧
        host_sumcheck.wide_values poly = ok wide ∧
        r1_wire.encode_value_slice (Array.to_slice wide) = ok enc ∧
        r1_wire.record row (alloc.vec.Vec.deref enc) = ok (.Ok rec) ∧
        (∃ parsed, r1_wire.parse_record row (alloc.vec.Vec.deref rec) = ok (.Ok parsed)) ∧
        (alloc.vec.Vec.deref rec).val.map sourceByte =
          framed4 (payload row.val).1 (payload row.val).2 ∧
        sampler.qm31_sample (sourceState z.squeezed) = ok chal ∧
        Array.update point1 (UScalar.cast .Usize round) chal = ok point2 ∧
        prover.check_extra_mask_challenges round point2 = ok (.Ok ()) ∧
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 output (alloc.vec.Vec.deref rec) =
          ok output1 ∧
        Array.index_usize point2 (UScalar.cast .Usize round) = ok q1 ∧
        aspis_core.state_only_sumcheck.evaluate_state_only_polynomial poly q1 = ok q2 ∧
        (if round < 9#u32 then
          ∃ qf, Array.index_usize point2 (UScalar.cast .Usize round) = ok qf ∧
            host_sumcheck.Folded.fold tables round qf = ok tables1
         else tables1 = tables) ∧
        FoldedLoopModelTrace fnInst H x payload columns n z.advanced output1 compose1 tables1
          point2 q2 (U32.wrapping_add round 1#u32) post

/-- Whole folded-sumcheck loop query & state equality: `proveSumcheckFoldedLoopProgram` over `n`
remaining rounds (`round + n = 10`) emits the EXACT `3 * n` duplex oracle queries of
`rowsCode3 x payload (15 + round) n s` and advances the transcript to
`(Semantic.rows x H payload (15 + round) n s).state` with `next_row = 25#u8`. -/
theorem stage7_folded_loop_whole_eq {A F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (H : Hash) (x : Public) (payload : Nat → Fin 256 × Bytes)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize) :
    ∀ (n : Nat) (s : State) (output : alloc.vec.Vec U8) (compose : F)
      (tables : host_sumcheck.Folded) (point : Array aspis_core.field.QM31 10#usize)
      (running : aspis_core.field.QM31) (round : U32)
      (post : Array aspis_core.field.QM31 10#usize → aspis_core.field.QM31 →
        alloc.vec.Vec U8 → F → Prop)
      (next : (core.result.Result ((Array aspis_core.field.QM31 10#usize) × aspis_core.field.QM31)
          r1_wire.Error) × r1_wire.SemanticTranscript Hash × alloc.vec.Vec U8 × F →
        Program Bytes State (Result A)),
      round.val + n = 10 →
      FoldedLoopModelTrace fnInst H x payload columns n s output compose tables point running
        round post →
      ∃ pointF runningF outputF composeF,
        post pointF runningF outputF composeF ∧
        (eval H (proveSumcheckFoldedLoopProgram fnInst n
          { state := sourceState s, hash := H,
            next_row := U8.wrapping_add 15#u8 (UScalar.cast .U8 round) }
          output columns compose tables point running round next)).1 =
          (eval H (rowsCode3 x payload (15 + round.val) n s)).1 ++
            (eval H (next (.Ok (pointF, runningF),
              { state := sourceState (Semantic.rows x H payload (15 + round.val) n s).state,
                hash := H, next_row := 25#u8 }, outputF, composeF))).1 := by
  intro n
  induction n with
  | zero =>
    intro s output compose tables point running round post next hn htr
    obtain ⟨val, val1, compose1, hpc, hcm, hne, hpost⟩ := htr
    have hrow25 : U8.wrapping_add 15#u8 (UScalar.cast .U8 round) = 25#u8 := by
      apply UScalar.eq_of_val_eq
      have hr10 : round.val = 10 := by omega
      have hcast := u8_cast_u32_val round (by omega)
      have h15 : (15#u8).val = 15 := rfl
      rw [u8_wrap_add_val 15#u8 (UScalar.cast .U8 round) (by omega), h15, hcast, hr10]
      rfl
    refine ⟨point, running, output, compose1, hpost, ?_⟩
    unfold proveSumcheckFoldedLoopProgram
    simp only [hpc, result_program_ok, hcm, hne, Bool.false_eq_true, ↓reduceIte, hrow25,
      rowsCode3, Semantic.rows, eval, List.nil_append]
  | succ m ih =>
    intro s output compose tables point running round post next hn htr
    have hr : round.val < 10 := by omega
    have hrowv := stage7_row_val round hr
    have hnxt : (U32.wrapping_add round 1#u32).val = round.val + 1 := by
      simp [U32.wrapping_add_val_eq, U32.size, U32.numBits]; omega
    obtain ⟨vals, point1, compose1, poly, q, wide, enc, rec, chal, point2, output1, q1, q2,
      tables1, hrv, hinterp, hbd, hne, hwide, henc, hrec, hparse, hframed, hchal, hupd, hchk,
      hext, hidx, hevalp, hfold, hrest⟩ := htr
    have hrow24 : (U8.wrapping_add 15#u8 (UScalar.cast .U8 round)).val ≤ 24 := by omega
    have hrowSucc := stage7_row_succ round hr
    obtain ⟨pointF, runningF, outputF, composeF, hpost, htail⟩ :=
      ih (rowAnswers4 x H s (15 + round.val) (payload (15 + round.val)).1
            (payload (15 + round.val)).2).advanced
        output1 compose1 tables1 point2 q2 (U32.wrapping_add round 1#u32) post next
        (by omega) (by simpa only [hrowv] using hrest)
    refine ⟨pointF, runningF, outputF, composeF, hpost, ?_⟩
    unfold proveSumcheckFoldedLoopProgram proveFoldedRoundProgram finishRoundProgram
    simp only [hrv, result_program_ok, hinterp, hbd, hne, Bool.false_eq_true, ↓reduceIte,
      hwide, henc, hrec]
    rw [stage7_semantic_row_queries_eq H x s (U8.wrapping_add 15#u8 (UScalar.cast .U8 round))
      hrow24 (payload (15 + round.val)).1 (payload (15 + round.val)).2
      (alloc.vec.Vec.deref rec) hparse (by simpa only [hrowv] using hframed) chal
      (by simpa only [hrowv] using hchal)]
    simp only [hupd, hchk, hext, hidx, hevalp, result_program_ok, hrowSucc, hrowv]
    by_cases hlt : round < 9#u32
    · rw [if_pos hlt] at hfold ⊢
      obtain ⟨qf, hqf, hfold_ok⟩ := hfold
      have hqeq : qf = q1 := Result.ok_injective (hqf.symm.trans hidx)
      subst hqeq
      rw [hfold_ok, result_program_ok]
      rw [htail, hnxt, rowCode4_eq_stepCode3_reads', rowAnswers4_advanced_eq_step_state']
      simp only [rowsCode3, Semantic.rows, eval_bind, stepCode3_eval, eval, List.append_assoc,
        List.nil_append, show 15 + (round.val + 1) = (15 + round.val) + 1 by omega]
    · rw [if_neg hlt] at hfold ⊢
      subst hfold
      rw [htail, hnxt, rowCode4_eq_stepCode3_reads', rowAnswers4_advanced_eq_step_state']
      simp only [rowsCode3, Semantic.rows, eval_bind, stepCode3_eval, eval, List.append_assoc,
        List.nil_append, show 15 + (round.val + 1) = (15 + round.val) + 1 by omega]

/-- Whole Stage 7 equality (folded sumcheck rounds 0..9 = rows 15..24, followed by
`buildHelperTailProgram` rows 25..26): emits the EXACT 36 duplex oracle queries
`(eval H (rowsCode3 x payload 15 12 s)).1` and advances the semantic transcript to
`(Semantic.rows x H payload 15 12 s).state` with `next_row = 27#u8`. -/
theorem stage7_whole_eq {A F : Type}
    (fnInst : core.ops.function.FnMut F
      ((Array (Array aspis_core.field.QM31 29#usize) 3#usize) × (Array aspis_core.field.QM31 10#usize))
      (core.result.Result aspis_core.field.QM31 r1_wire.Error))
    (H : Hash) (x : Public) (payload : Nat → Fin 256 × Bytes)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : Pin3Fold.ColumnShape columns)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (s : State) (bytes15 : alloc.vec.Vec U8) (initial_claim : aspis_core.field.QM31)
    (compose : F) (tables0 : host_sumcheck.Folded)
    (htables : host_sumcheck.Folded.new columns = ok tables0)
    (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash → Program Bytes State (Result A))
    (htrace :
      let s25 := (Semantic.rows x H payload 15 10 s).state
      let z25 := rowAnswers4 x H s25 25 (payload 25).1 (payload 25).2
      let z26 := rowAnswers4 x H z25.advanced 26 (payload 26).1 (payload 26).2
      FoldedLoopModelTrace fnInst H x payload columns 10 s bytes15 compose tables0
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim 0#u32
      (fun alpha _ bytes16 _ =>
        ∃ (val39 : Array (Array aspis_core.field.QM31 29#usize) 3#usize)
          (st_b : Array U8 32#usize) (q4 q5 : aspis_core.field.QM31)
          (extras : Array aspis_core.field.QM31 29#usize)
          (a1 : Array aspis_core.field.wide_exact.WideExact 116#usize)
          (v25 rec25 bytes17 : alloc.vec.Vec U8)
          (scp25 : aspis_core.circle.SecureCirclePoint)
          (endpoint : Array aspis_core.field.wide_exact.WideExact 29#usize)
          (v26 rec26 bytes18 : alloc.vec.Vec U8)
          (scp26 : aspis_core.circle.SecureCirclePoint),
          host_semantic.point_claims columns alpha = ok (.Ok val39) ∧
          r1_wire.SemanticTranscript.impl.state oracleDigest
            { state := sourceState s25, hash := H, next_row := 25#u8 } = ok st_b ∧
          Array.index_usize alpha 8#usize = ok q4 ∧
          Array.index_usize alpha 9#usize = ok q5 ∧
          host_semantic.column_extras columns variant q4 q5 = ok extras ∧
          host_semantic.before_z0_values val39 extras = ok a1 ∧
          r1_wire.encode_value_slice (Array.to_slice a1) = ok v25 ∧
          r1_wire.record 25#u8 (alloc.vec.Vec.deref v25) = ok (.Ok rec25) ∧
          (∃ parsed, r1_wire.parse_record 25#u8 (alloc.vec.Vec.deref rec25) = ok (.Ok parsed)) ∧
          (alloc.vec.Vec.deref rec25).val.map sourceByte = framed4 (payload 25).1 (payload 25).2 ∧
          sampler.circle_sample (sourceState z25.squeezed)
            aspis_core.r0_transcript.CircleRow.First = ok scp25 ∧
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes16 (alloc.vec.Vec.deref rec25) =
            ok bytes17 ∧
          host_semantic.endpoint_values columns variant { x := scp25.x, y := scp25.y } =
            ok endpoint ∧
          r1_wire.encode_value_slice (Array.to_slice endpoint) = ok v26 ∧
          r1_wire.record 26#u8 (alloc.vec.Vec.deref v26) = ok (.Ok rec26) ∧
          (∃ parsed, r1_wire.parse_record 26#u8 (alloc.vec.Vec.deref rec26) = ok (.Ok parsed)) ∧
          (alloc.vec.Vec.deref rec26).val.map sourceByte = framed4 (payload 26).1 (payload 26).2 ∧
          sampler.circle_sample (sourceState z26.squeezed)
            aspis_core.r0_transcript.CircleRow.Second = ok scp26 ∧
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes17 (alloc.vec.Vec.deref rec26) =
            ok bytes18 ∧
          aspis_core.circle.SecureCirclePoint.Insts.CoreCmpPartialEqSecureCirclePoint.eq
            scp25 scp26 = ok false)) :
    ∃ (built : host_semantic.BuiltSemantics Hash),
      built.transcript =
        { state := sourceState (Semantic.rows x H payload 15 12 s).state,
          hash := H, next_row := 27#u8 } ∧
      (eval H (proveSumcheckProgram fnInst
        { state := sourceState s, hash := H, next_row := 15#u8 }
        bytes15 initial_claim columns compose
        (fun p => match p.1 with
          | .Err e => next (.Err e, commitments2)
          | .Ok val38 =>
            buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
              val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 p.2.1 p.2.2 val38
              next))).1 =
        (eval H (rowsCode3 x payload 15 12 s)).1 ++
          (eval H (next (.Ok built, commitments2))).1 := by
  have hfc : host_sumcheck.full_columns columns = ok true :=
    Pin3Fold.full_columns_true columns hcols
  obtain ⟨alpha, runningF, bytes16, composeF, hpost, hloop⟩ :=
    stage7_folded_loop_whole_eq fnInst H x payload columns 10 s bytes15 compose tables0
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) initial_claim 0#u32 _
      (fun out => match out.1 with
        | .Err e => next (.Err e, commitments2)
        | .Ok val38 =>
          buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
            val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 out.2.1 out.2.2.1
            val38 next)
      (by decide) htrace
  obtain ⟨val39, st_b, q4, q5, extras, a1, v25, rec25, bytes17, scp25, endpoint, v26, rec26,
    bytes18, scp26, hpc, hstb, hq4, hq5, hextras, ha1, hv25, hrec25, hp25, hfr25, hscp25, hext17,
    hend, hv26, hrec26, hp26, hfr26, hscp26, hext18, hneq⟩ := hpost
  let s25 := (Semantic.rows x H payload 15 10 s).state
  let z25 := rowAnswers4 x H s25 25 (payload 25).1 (payload 25).2
  let z26 := rowAnswers4 x H z25.advanced 26 (payload 26).1 (payload 26).2
  have ⟨hq12, hst12⟩ := rowsCode3_eval_add H x payload 10 2 15 s
  have hst12' : (Semantic.rows x H payload 15 12 s).state = z26.advanced := by
    rw [show (12 : Nat) = 10 + 2 from rfl, hst12]
    rfl
  refine ⟨{
      bytes := bytes18,
      transcript := { state := sourceState z26.advanced, hash := H, next_row := 27#u8 },
      challenges :=
        { lambda := val4, chi := val6, theta := val12,
          zc := Array.make 10#usize
            [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32],
          mu := val34, eta := val36 },
      alpha := alpha,
      state_before_z0 := st_b,
      roots := Array.make 2#usize [val, val10],
      columns := columns,
      z := Array.make 2#usize [scp25, scp26]
    }, ?_, ?_⟩
  · dsimp only
    rw [hst12']
  · unfold proveSumcheckProgram
    simp only [hfc, result_program_ok, ↓reduceIte, htables]
    have hrow15 : U8.wrapping_add 15#u8 (UScalar.cast .U8 (0#u32)) = 15#u8 := by decide
    rw [← hrow15]
    rw [hloop]
    rw [show 15 + (0#u32).val = 15 from rfl]
    unfold buildHelperTailProgram
    simp only [hpc, result_program_ok, hstb, hq4, hq5, hextras, ha1, hv25, hrec25]
    rw [stage7_circle_row25_queries_eq H x s25 (payload 25).1 (payload 25).2
      (alloc.vec.Vec.deref rec25) hp25 hfr25 scp25 hscp25]
    simp only [hext17, hend, hv26, hrec26, result_program_ok]
    rw [stage7_circle_row26_queries_eq H x z25.advanced (payload 26).1 (payload 26).2
      (alloc.vec.Vec.deref rec26) hp26 hfr26 scp26 hscp26]
    simp only [hext18, hneq, Bool.false_eq_true, ↓reduceIte, result_program_ok]
    rw [show (12 : Nat) = 10 + 2 from rfl, hq12]
    have htwo : (eval H (rowsCode3 x payload (15 + 10) 2 s25)).1 =
        (eval H (rowCode4 x s25 25 (payload 25).1 (payload 25).2)).1 ++
        (eval H (rowCode4 x z25.advanced 26 (payload 26).1 (payload 26).2)).1 := by
      rw [rowCode4_eq_stepCode3_reads', rowCode4_eq_stepCode3_reads']
      simp only [rowsCode3, eval_bind, stepCode3_eval, eval, List.append_nil]
      rfl
    rw [htwo]
    simp only [List.append_assoc]
    rfl

#print axioms prove_sumcheck_folded_complete_with_redo
#print axioms stage7_folded_loop_whole_eq
#print axioms stage7_whole_eq

end PTOP.R2L.Stages
end
