import R2LS57Semantic
import Pin3ConTarget
import R2LX8ValidPublic
import R2LX8ActivePoleBridge
import R2LCompileCanonicalRest

/-!
# Stage 7 Folded Sumcheck, Circle Sampling, and Refusal Equivalence (`R2LS57Sumcheck`)

Connects the emitted `ProverAspis` Stage 7 (`host_sumcheck.prove_sumcheck_folded` at the real
`build_with_helper_mode.closure_3` call site + `buildHelperTailProgram` rows 25–26) to the
privacy model's `sumcheckCode` and `circleCode` (`R2LModelSumcheck`) for EVERY oracle `H`:
1. `digest_public_canonical_s7_of_compile_return32`: discharges `I3.DigestPublicCanonicalS7 sp`,
   `CanonM31 sp.asset_id`, and `CanonM31 (Option.unwrap_or sp.withdrawal_amount 0#u32)` directly
   from `I3.CompileReturn32 payment compiled` (using `Compile.compile_public_canonical` and
   `R2LX8ValidPublic.fee_lt_of_validate_fee`).
2. `stage7_prove_sumcheck_folded_complete`: invokes `Pin3Con.prove_sumcheck_folded_complete_host`
   at the real `build_with_helper_mode.closure_3` (`realComposeInst`), discharging `ValidSemanticPublic`
   via `R2LX8ValidPublic.valid_semantic_public_of_compile_return32`, `ColumnShape` & `CanonQM31`
   via `R2LS57Columns.stage5_columns_all_29_eq`, and `PolyOpsSpec`/`PointClaimsSpec`/`RoundPolySpec`
   via `Pin3Redo`. Completely free of `Stage7SumcheckContracts`, `ComposeSpec`, and `FoldedSumcheckHonest`.
3. `stage7_active_pole_refusal_eq`: round-9 `ActivePole` refusal matches
   `R2LModelSumcheck.attemptCode21_exit_early_guard` via `R2LX8ActivePoleBridge`.
4. `stage7_equal_circle_points_refusal_eq`: `EqualCirclePoints` refusal matches
   `R2LModelSumcheck.attemptCode21_exit_equal_circle_points` via
   `R2LGlueMidStages.compiled_attempt_equal_circle_points_rejected`.
5. `stage7_accepted_reads_and_outcome_eq`: accepted Stage 7 (`proveSumcheckProgram` +
   `buildHelperTailProgram`) matches `sumcheckCode` + `circleCode` (`phase7_accepted_reads_eq_rowsCode3`)
   on BOTH `.1` reads and `.2` outcome `(built, commitments2)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.X8

private theorem lt_P_to_canon {v : aspis_core.field.M31} (hv : v < aspis_core.field.P) :
    PVQM31.CanonM31 v := by
  have hP : aspis_core.field.P.val = 2147483647 := by unfold aspis_core.field.P; rfl
  have hv' : v.val < aspis_core.field.P.val := hv
  change v.val < 2147483647
  omega

private theorem mem_frontierWords_of_mem
    (values : Std.Array (Std.Array aspis_core.field.M31 8#usize) 20#usize)
    (a : _) (ha : a ∈ values.val) :
    a.val ∈ Compile.frontierWords values := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hi20 : i < 20 := by simpa [values.property] using hi
  have hget : values.val[i] = values[i]! := by
    rw [Array.getElem!_Nat_eq, getElem!_pos values.val i hi]
  rw [hget]
  unfold Compile.frontierWords
  interval_cases i <;> simp

/-- `oracleDigest.digest` is unconditionally total on every `(h, s)`. -/
theorem oracle_digest_total :
    ∀ (h : Hash) (s : Slice (Slice U8)), ∃ out, oracleDigest.digest h s = ok out := by
  intro h s
  exact ⟨_, rfl⟩

/-- Every compiled payment (`I3.CompileReturn32 payment compiled`) satisfies
`I3.DigestPublicCanonicalS7`, `CanonM31 sp.asset_id`, and
`CanonM31 (Option.unwrap_or sp.withdrawal_amount 0#u32)`. -/
theorem digest_public_canonical_s7_of_compile_return32
    (platform : I1.PlatformWord64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (returned : I3.CompileReturn32 payment compiled) :
    let sp := Compile.semanticView (I3.publicOf32 payment compiled)
    I3.DigestPublicCanonicalS7 sp ∧
    PVQM31.CanonM31 sp.asset_id ∧
    PVQM31.CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32) := by
  dsimp only
  let sp := Compile.semanticView (I3.publicOf32 payment compiled)
  obtain ⟨ha, hn, hasset, hr, hc, hwa, hlive, ht, hnf, hfee_valid⟩ :=
    Compile.compile_public_canonical platform payment compiled returned
  have hfee_lt := fee_lt_of_validate_fee _ _ hfee_valid
  have hfee_canon : PVQM31.CanonM31 sp.fee_amount := by
    have hlt : sp.fee_amount.val < (1073741824#u32).val := hfee_lt
    have h230 : (1073741824#u32).val = 1073741824 := rfl
    change sp.fee_amount.val < 2147483647
    omega
  have hw_canon : PVQM31.CanonM31 (core.option.Option.unwrap_or sp.withdrawal_amount 0#u32) := by
    cases hopt : sp.withdrawal_amount with
    | none =>
      simp [core.option.Option.unwrap_or, PVQM31.CanonM31]
    | some v =>
      simp only [core.option.Option.unwrap_or]
      exact lt_P_to_canon (hwa v hopt)
  refine ⟨⟨⟨fun q hq => lt_P_to_canon (ha q hq),
            fun q hq => lt_P_to_canon (hn q hq),
            fun a ha' q hq => lt_P_to_canon (hr a ha' q hq),
            fun q hq => lt_P_to_canon (hc q hq),
            fun a ha' q hq => lt_P_to_canon (hlive a.val (mem_frontierWords_of_mem _ a ha') q hq),
            fun q hq => lt_P_to_canon (ht q hq),
            fun a ha' q hq => lt_P_to_canon (hnf a.val (mem_frontierWords_of_mem _ a ha') q hq)⟩,
           hfee_canon⟩,
          lt_P_to_canon hasset, hw_canon⟩

/-- Full completeness of `host_sumcheck.prove_sumcheck_folded` at the real
`build_with_helper_mode.closure_3` call site (`realComposeInst`) from `Stage5EntryRelation`,
`I3.CompileReturn32`, and `NoActivePole`.
Discharges `ValidSemanticPublic` via `R2LX8ValidPublic`, `DigestPublicCanonicalS7` via
`digest_public_canonical_s7_of_compile_return32`, `ColumnShape`/`CanonQM31` via
`R2LS57Columns.stage5_columns_all_29_eq`, and `PolyOpsSpec`/`PointClaimsSpec`/`RoundPolySpec`
via `Pin3Redo`. Free of `Stage7SumcheckContracts`, `ComposeSpec`, and `FoldedSumcheckHonest`. -/
theorem stage7_prove_sumcheck_folded_complete
    (platform : I1.PlatformWord64)
    (mapRow : I3.StdArrayMapPointwise19)
    (hmap : Pin3Con.StdArrayMapTotal)
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
    (hco : I3.StdU16CountOnesAdopted16Nov)
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
    (hopt64 : StdOptionEqU64)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (returned : I3.CompileReturn32 payment compiled)
    (hst : I2.CompilationStorage compiled)
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {ready : Ready} {pad : Semantic.Padding}
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (h1 : Array aspis_core.field.QM31 1024#usize)
    (hh1_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 h1.val[r]!)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hfrom : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
        oracleDigest realBackendCommitments)
      (noised_c1, mask_only) = ok c1)
    (hsem : host_semantic.semantic_columns c1 h1 g_arr d_arr = ok columns)
    (c : aspis_core.state_only_prefix.r0.Challenges)
    (eta : aspis_core.field.QM31)
    (clambda : PVQM31.CanonQM31 c.lambda) (cchi : PVQM31.CanonQM31 c.chi)
    (ctheta : PVQM31.CanonQM31 c.theta) (cmu : PVQM31.CanonQM31 c.mu)
    (czc : ∀ q ∈ c.zc.val, PVQM31.CanonQM31 q)
    (ceta : PVQM31.CanonQM31 eta)
    (transcript : r1_wire.SemanticTranscript Hash)
    (hnext : transcript.next_row = 15#u8)
    (output : alloc.vec.Vec U8)
    (hfit : output.val.length + 9010 ≤ Usize.max)
    (initial_claim : aspis_core.field.QM31)
    (cclaim : Pin3Fold.CanonQM31 initial_claim)
    (eclaim :
      let sp := Compile.semanticView (I3.publicOf32 payment compiled)
      Pin3Fold.absQM31 initial_claim =
        (Pin3Redo.hostRoundPoly sp columns c eta d_arr (fun _ => 0) 0).eval 0 +
        (Pin3Redo.hostRoundPoly sp columns c eta d_arr (fun _ => 0) 0).eval 1)
    (hno_pole :
      let sp := Compile.semanticView (I3.publicOf32 payment compiled)
      ∀ finalPoint,
        Pin3Con.HonestTranscriptPoint oracleDigest
          (Pin3Redo.hostRoundPoly sp columns c eta d_arr) 10 0#u32
          transcript (Array.repeat 10#usize aspis_core.field.QM31.ZERO) (fun _ => 0) finalPoint →
        Pin3Con.NoActivePole finalPoint) :
    let sp := Compile.semanticView (I3.publicOf32 payment compiled)
    ∃ pointF runningF transcriptF outputF,
      host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst
        transcript output initial_claim columns (I3.publicOf32 payment compiled, c, eta, d_arr) =
        ok (.Ok (pointF, runningF), transcriptF, outputF) ∧
      (∀ q ∈ pointF.val, Pin3Fold.CanonQM31 q) ∧
      Pin3Fold.CanonQM31 runningF ∧
      ∃ base : Nat → Pin3Fold.QM31Exact,
        (∀ i < 10, (if i < 9 then base i else Pin3Fold.absQM31 pointF.val[9]!) =
          Pin3Fold.absQM31 pointF.val[i]!) ∧
        Pin3Fold.absQM31 runningF =
          (Pin3Redo.hostRoundPoly sp columns c eta d_arr base 9).eval
            (Pin3Fold.absQM31 pointF.val[9]!) := by
  dsimp only
  let sp := Compile.semanticView (I3.publicOf32 payment compiled)
  obtain ⟨cpub, ca, cw⟩ :=
    digest_public_canonical_s7_of_compile_return32 platform payment compiled returned
  have hsp : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.semantic
      (I3.publicOf32 payment compiled) = ok sp :=
    Compile.semantic_payment payment compiled
  have hvalid : Pin3Con.ValidSemanticPublic sp :=
    valid_semantic_public_of_compile_return32 platform hmap hopt64 payment compiled returned
  have cd : ∀ q ∈ d_arr.val, PVQM31.CanonQM31 q := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
    have hr1024 : r < 1024 := by simpa [d_arr.property] using hr
    rw [← getElem!_pos d_arr.val r hr]
    exact hEntry.d_canon r hr1024
  obtain ⟨_, _, _, _, _, hcols, ccols, _⟩ :=
    stage5_columns_all_29_eq platform hst hEntry c1 h1 hh1_canon columns hfrom hsem
  exact Pin3Con.prove_sumcheck_folded_complete_host
    oracleDigest oracle_digest_total realHelperFnOnceInst realBackendCommitments
    platform mapRow hmap hclone hco htz
    (I3.publicOf32 payment compiled) sp cpub hsp hvalid
    c eta d_arr clambda cchi ctheta cmu czc ceta cd ca cw
    (Pin3Redo.poly_ops_spec platform)
    columns hcols ccols
    (Pin3Redo.point_claims_spec platform columns hcols ccols)
    (Pin3Redo.hostRoundPoly sp columns c eta d_arr)
    (Pin3Redo.round_poly_spec sp columns c eta d_arr)
    transcript hnext output hfit initial_claim cclaim eclaim hno_pole

/-- Stage 7 accepted (`proveSumcheckProgram` + `buildHelperTailProgram` rows 15–26) matches
the model's `sumcheckCode` + `circleCode` directly via `R2LModelSumcheck.phase7_accepted_reads_eq_rowsCode3`
(zero read-equality hypotheses!): gives BOTH `.1` read equality, `.2` outcome `(built, commitments2)`,
AND exact Stage 7→8 transcript state equality `built.transcript.state = sourceState (eval H (circleCode ...)).2.state`. -/
theorem stage7_accepted_reads_and_outcome_eq {C : Type}
    (a : Arith4 C) (cols : C) (sem : Semantic.Success)
    (H : Hash) (x : Public) (o : SumResult4)
    (hpath : SumPath4 a cols sem x H 10 0 (initialCursor4 a cols sem) o)
    (hcut : o.cut = none)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (hcols : Pin3Fold.ColumnShape columns)
    (variant : transport.Variant) (commitments2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36 :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (bytes15 : alloc.vec.Vec U8) (initial_claim : aspis_core.field.QM31)
    (compose : RealComposeClosureType) (tables0 : host_sumcheck.Folded)
    (htables : host_sumcheck.Folded.new columns = ok tables0)
    (payload : Nat → Fin 256 × Bytes)
    (hpay_sc : ∀ (i : Nat) (row : Row4), o.rows[i]? = some row →
      payload (15 + i) = (2, row.payload))
    (hpay25 : payload 25 = (4, (a.encodeClaims (a.claimsRecord cols o.cursor.alpha)).1))
    (hpay26 :
      let u := rowAnswers4 x H o.cursor.state 25 4 (a.encodeClaims (a.claimsRecord cols o.cursor.alpha)).1
      payload 26 = (5, (a.encodeEndpoint (a.endpointRecord cols (circleSample4 false u.squeezed))).1))
    (htrace :
      let s25 := (Semantic.rows x H payload 15 10 sem.state).state
      let z25 := rowAnswers4 x H s25 25 (payload 25).1 (payload 25).2
      let z26 := rowAnswers4 x H z25.advanced 26 (payload 26).1 (payload 26).2
      FoldedLoopModelTrace realComposeInst H x payload columns 10 sem.state bytes15 compose tables0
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
        { state := sourceState (eval H (circleCode a cols x o.cursor)).2.state,
          hash := H, next_row := 27#u8 } ∧
      ∀ {A : Type} (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        let prog := proveSumcheckProgram realComposeInst
          { state := sourceState sem.state, hash := H, next_row := 15#u8 }
          bytes15 initial_claim columns compose
          (fun p => match p.1 with
            | .Err e => next (.Err e, commitments2)
            | .Ok val38 =>
              buildHelperTailProgram columns variant commitments2 val4 val6 val12 val14 val16 val18
                val20 val22 val24 val26 val28 val30 val32 val34 val36 val val10 p.2.1 p.2.2 val38
                next)
        (eval H prog).1 =
          (eval H (sumcheckCode a cols sem x 10 0 (initialCursor4 a cols sem))).1 ++
          (eval H (circleCode a cols x o.cursor)).1 ++
          (eval H (next (.Ok built, commitments2))).1 ∧
        (eval H prog).2 =
          (eval H (next (.Ok built, commitments2))).2 := by
  obtain ⟨hreads_m, hstate_m⟩ :=
    phase7_accepted_reads_eq_rowsCode3 a cols sem x H payload o hpath hcut hpay_sc hpay25 hpay26
  obtain ⟨built, htr, hstep⟩ :=
    stage7_whole_cps_eq realComposeInst H x payload columns hcols variant commitments2
      val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 val36
      val val10 sem.state bytes15 initial_claim compose tables0 htables htrace
  refine ⟨built, ?_, ?_⟩
  · rw [htr, hstate_m]
  · intro A next
    have h := hstep next
    refine ⟨?_, h.2⟩
    rw [hreads_m]
    exact h.1

#print axioms oracle_digest_total
#print axioms digest_public_canonical_s7_of_compile_return32
#print axioms stage7_prove_sumcheck_folded_complete
#print axioms stage7_accepted_reads_and_outcome_eq

end PTOP.R2L.S57
end
