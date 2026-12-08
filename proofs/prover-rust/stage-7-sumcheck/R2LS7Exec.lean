import R2LS7CircleTail

/-!
# Stage 7 Step 4: Whole Stage-7 Forward Execution Theorem (`R2LS7Exec`)

Assembles `R2LS7PrefixPayloads`, `R2LS7InitialClaim`, `R2LS7SumcheckRoundStep`,
`R2LS7SumcheckRounds`, `R2LS7CircleHelpers`, and `R2LS7CircleTail` into `stage7_exec_forward`:
for every oracle `H`, from `Stage7Entry` directly after the accepted semantic rows `0..14`,
`stage7EmittedCont` / `stage7ContProgram` executes the 10 folded sumcheck rounds (`rows 15..24`)
and the two circle-point rows (`rows 25..26`) for THIS run's concrete `enc`, `alpha`, `z0`, `z1`,
and returns one of the three matched outcomes (`Stage7Outcome`):
1. `activePole`: round-9 pole (`r1_wire.Error.ActivePole` / `verifier.Error.Rejected`) matched to
   `sc.2.cut = some (.extraMask 9)`, `r4 = finishSum4 jcall sc.2 (.extraMask 9)`, and `suffixCode4`;
2. `equalCirclePoints`: equal circle points (`r1_wire.Error.EqualCirclePoints` /
   `verifier.Error.Rejected`) matched to `sc.2.cut = none`, `circ.2.equalPoints = true`,
   `m5.z0 = m5.z1`, `r4 = finishCircle4 jcall sc.2 circ.2`, and `suffixCode4`;
3. `accepted`: `(built, backend2)` with `sc.2.cut = none`, `circ.2.equalPoints = false`,
   `m5.z0 ≠ m5.z1`, `r4.cut = .success`, `suffixCode4` alignment, and ALL 12 fields of
   `Stage5To7HandoffValues` (= fields 6 to 17 of `PTOP.R2L.S8.Stage7To8Values`) for THIS run.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

noncomputable section
namespace PTOP.R2L.S7

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.ConsumerBridge
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Facts
open PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.X8 PTOP.R2L.S57

/-! ## 1. Three-Way Outcome Type (`Stage7OutcomeCore` & `Stage7Outcome`) -/

/-- Inductive core of `Stage7Outcome` with named constructors `.activePole`, `.equalCirclePoints`,
and `.accepted` (existentials over the concrete values returned by `stage7EmittedCont`). -/
inductive Stage7OutcomeCore
    (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (x : Public)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (backend2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (tr15 : r1_wire.SemanticTranscript Hash)
    (bytes15 : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (jcall : JointCall SRun)
    (semSucc : Semantic.Success)
    (a4 : Arith4 (Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize ×
      Array aspis_core.field.QM31 1024#usize ×
      aspis_core.state_only_prefix.r0.Challenges × aspis_core.field.QM31))
    (cols4 : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize ×
      Array aspis_core.field.QM31 1024#usize ×
      aspis_core.state_only_prefix.r0.Challenges × aspis_core.field.QM31)
    (sc : View Bytes State SumResult4)
    (circ : View Bytes State CircleResult4)
    (r4 : Result4)
    (m5 : Material5)
    (columnsModel : Fin 29 → Fin 1024 → E5) : Prop where
  | activePole (finalPoint : Array aspis_core.field.QM31 10#usize) :
      ¬ Pin3Con.NoActivePole finalPoint →
      stage7EmittedCont pub columns dc backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        val val10 tr15 bytes15 initial_claim =
        ok (.Err r1_wire.Error.ActivePole, backend2) →
      (∀ {A : Type} (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        eval H (stage7ContProgram pub columns dc backend2
          val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
          val val10 tr15 bytes15 initial_claim next) =
        (sc.1 ++ (eval H (next (.Err r1_wire.Error.ActivePole, backend2))).1,
         (eval H (next (.Err r1_wire.Error.ActivePole, backend2))).2)) →
      eval H (suffixCode4 a4 cols4 semSucc x jcall) = (sc.1, r4) →
      sc.2.cut = some (.extraMask 9) →
      r4 = finishSum4 jcall sc.2 (.extraMask 9) →
      r4.cut = .sumcheck (.extraMask 9) →
      prover.semantic_error r1_wire.Error.ActivePole = ok verifier.Error.Rejected →
      Stage7OutcomeCore H pub x columns dc backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        val val10 tr15 bytes15 initial_claim jcall semSucc a4 cols4 sc circ r4 m5 columnsModel
  | equalCirclePoints :
      stage7EmittedCont pub columns dc backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        val val10 tr15 bytes15 initial_claim =
        ok (.Err r1_wire.Error.EqualCirclePoints, backend2) →
      (∀ {A : Type} (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        eval H (stage7ContProgram pub columns dc backend2
          val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
          val val10 tr15 bytes15 initial_claim next) =
        (sc.1 ++ circ.1 ++ (eval H (next (.Err r1_wire.Error.EqualCirclePoints, backend2))).1,
         (eval H (next (.Err r1_wire.Error.EqualCirclePoints, backend2))).2)) →
      eval H (suffixCode4 a4 cols4 semSucc x jcall) = (sc.1 ++ circ.1, r4) →
      sc.2.cut = none →
      circ.2.equalPoints = true →
      m5.z0 = m5.z1 →
      r4 = finishCircle4 jcall sc.2 circ.2 →
      r4.cut = .equalCirclePoints →
      prover.semantic_error r1_wire.Error.EqualCirclePoints = ok verifier.Error.Rejected →
      Stage7OutcomeCore H pub x columns dc backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        val val10 tr15 bytes15 initial_claim jcall semSucc a4 cols4 sc circ r4 m5 columnsModel
  | accepted (built : host_semantic.BuiltSemantics Hash)
      (encs : Fin 10 → alloc.vec.Vec U8) :
      stage7EmittedCont pub columns dc backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        val val10 tr15 bytes15 initial_claim =
        ok (.Ok built, backend2) →
      (∀ {A : Type} (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        eval H (stage7ContProgram pub columns dc backend2
          val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
          val val10 tr15 bytes15 initial_claim next) =
        (sc.1 ++ circ.1 ++ (eval H (next (.Ok built, backend2))).1,
         (eval H (next (.Ok built, backend2))).2)) →
      eval H (suffixCode4 a4 cols4 semSucc x jcall) = (sc.1 ++ circ.1, r4) →
      sc.2.cut = none →
      sc.2.rows.length = 10 →
      (∀ i : Fin 10, ∃ rk : Row4,
        sc.2.rows[i.val]? = some rk ∧
        rk.row = 15 + i.val ∧
        rk.tag = 2 ∧
        rk.payload = (encs i).val.map sourceByte ∧
        (encs i).val.length = 896) →
      circ.2.equalPoints = false →
      m5.z0 ≠ m5.z1 →
      r4 = finishCircle4 jcall sc.2 circ.2 →
      r4.cut = .success →
      (∀ opOpt : Option OpeningResult6,
        let o : Result6 := ⟨r4, opOpt⟩
        let c2Root := rootData8 o.priorResult.priorCall.privateRun.events .C2
        let payload := s57SemanticPayloadOf c2Root (s57PriorRecords o)
        Stage5To7HandoffValues built backend2 m5 circ.2.state o columnsModel payload) →
      Stage7OutcomeCore H pub x columns dc backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        val val10 tr15 bytes15 initial_claim jcall semSucc a4 cols4 sc circ r4 m5 columnsModel

/-- Complete Stage-7 outcome with all model quantities (`x`, `a4`, `cols4`, `sc`, `circ`, `r4`,
`m5`, `columnsModel`) given BY DEFINITION from `(payment, compiled, noised_c1, mask_only, d_arr,
g_arr, jcall, semSucc, m4, H)`. -/
abbrev Stage7Outcome
    (H : Hash)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr : Array aspis_core.field.QM31 1024#usize)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (backend2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (tr15 : r1_wire.SemanticTranscript Hash)
    (bytes15 : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31)
    (jcall : JointCall SRun)
    (semSucc : Semantic.Success)
    (m4 : Material4) : Prop :=
  let pub := I3.publicOf32 payment compiled
  let x := Compile.sourcePublic pub
  let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
  let cols4 := a4.columns (restrictMaterial4 m4)
  let sc := eval H (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))
  let circ := eval H (circleCode a4 cols4 x sc.2.cursor)
  let r4 : Result4 := match sc.2.cut with
    | some why => finishSum4 jcall sc.2 why
    | none => finishCircle4 jcall sc.2 circ.2
  let m5 : Material5 := ⟨m4, sc.2.cursor.alpha, circ.2.z0, circ.2.z1⟩
  let columnsModel : Fin 29 → Fin 1024 → E5 :=
    s57ColumnsModel noised_c1 mask_only d_arr g_arr semSucc.helper
  Stage7OutcomeCore H pub x columns dc backend2
    val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
    val val10 tr15 bytes15 initial_claim jcall semSucc a4 cols4 sc circ r4 m5 columnsModel

/-! ## 2. Main Theorem `stage7_exec_forward` -/

private theorem suffixCode4_eval_of_cut_some {C : Type} (a : Arith4 C) (cols : C)
    (s : Semantic.Success) (x : Public) (p : JointCall SRun) (H : Hash) (why : SumCut4)
    (hcut : (eval H (sumcheckCode a cols s x 10 0 (initialCursor4 a cols s))).2.cut = some why) :
    let sc := eval H (sumcheckCode a cols s x 10 0 (initialCursor4 a cols s))
    eval H (suffixCode4 a cols s x p) = (sc.1, finishSum4 p sc.2 why) := by
  intro sc
  unfold suffixCode4
  rw [eval_bind]
  change (sc.1 ++ (eval H (match sc.2.cut with
    | some w => .done (finishSum4 p sc.2 w)
    | none => _)).1,
    (eval H (match sc.2.cut with
    | some w => .done (finishSum4 p sc.2 w)
    | none => _)).2) = _
  rw [hcut]
  simp [eval]

private theorem suffixCode4_eval_of_cut_none {C : Type} (a : Arith4 C) (cols : C)
    (s : Semantic.Success) (x : Public) (p : JointCall SRun) (H : Hash)
    (hcut : (eval H (sumcheckCode a cols s x 10 0 (initialCursor4 a cols s))).2.cut = none) :
    let sc := eval H (sumcheckCode a cols s x 10 0 (initialCursor4 a cols s))
    let circ := eval H (circleCode a cols x sc.2.cursor)
    eval H (suffixCode4 a cols s x p) = (sc.1 ++ circ.1, finishCircle4 p sc.2 circ.2) := by
  intro sc circ
  unfold suffixCode4
  rw [eval_bind]
  change (sc.1 ++ (eval H (match sc.2.cut with
    | some w => .done (finishSum4 p sc.2 w)
    | none => bind (circleCode a cols x sc.2.cursor) fun z => .done (finishCircle4 p sc.2 z))).1,
    (eval H (match sc.2.cut with
    | some w => .done (finishSum4 p sc.2 w)
    | none => bind (circleCode a cols x sc.2.cursor) fun z => .done (finishCircle4 p sc.2 z))).2) = _
  rw [hcut]
  simp [eval_bind, eval]
  exact ⟨rfl, rfl⟩

/-- Stage 7 forward execution theorem: for every oracle `H`, from `Stage7Entry`, the continuation
of `host_semantic.build_with_material` (`stage7EmittedCont` / `stage7ContProgram`) either returns
one of the two matched Stage-7 refusals (`ActivePole` of round 9, `EqualCirclePoints`) with the
model's outcome, or returns `(built, backend2)` with ALL 12 fields of `Stage5To7HandoffValues`
(fields 6 to 17 of `PTOP.R2L.S8.Stage7To8Values`) for THIS run's concrete `enc`, `alpha`, `z0`, `z1`. -/
theorem stage7_exec_forward
    {payment : I3.Payment32} {compiled : I1.Compilation}
    {noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation}
    {mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize}
    {d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize}
    {c1_salts c2_salts : host_commitment.PrivateSalts}
    {domain : host_commitment.EncodingDomain}
    {messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {a : Nat} {c0 : Coins} {store0 : Store} {hist0 : History} {witness0 : Witness}
    {ready : Ready} {pad : Semantic.Padding}
    {prior : List EEvent} {H_call : Hash} {n_pre : Nat} {helper : Semantic.Helper}
    {val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta :
      aspis_core.field.QM31}
    {bytes15 : alloc.vec.Vec U8}
    {backend2 : prover.Backend Hash}
    {tr15 : r1_wire.SemanticTranscript Hash}
    {columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize}
    {dc : Array aspis_core.field.QM31 1024#usize}
    {initial_claim : aspis_core.field.QM31}
    {val val10 : Array U8 32#usize}
    {semSucc : Semantic.Success}
    -- [Class 1: Adopted 64-bit Rust standard library rows]
    (R : GuardLibraryRows2)
      -- Satisfied by 64-bit Rust stdlib (`GuardLibraryRows2` in `R2LGuards2CallSites`).
    (mapRow : I3.StdArrayMapPointwise19)
      -- Satisfied by `[T; N]::map` (`I3`).
    (hco : I3.StdU16CountOnesAdopted16Nov)
      -- Satisfied by `u16::count_ones` (`I3`).
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
      -- Satisfied by `u16::trailing_zeros` (`I3`).
    (hAny : StdIteratorAnyRangeUsize)
      -- Satisfied by `AspisContracts.CoreIteratorAny.rangeUsizeProver`.
    (hPair : StdPairEqUsize)
      -- Satisfied by `AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver`.
    -- [Class 2: Monomorphic Rust standard library contracts]
    (hmap : Pin3Con.StdArrayMapTotal)
      -- Satisfied by `core::array::map` (`Pin3ConFieldTotal`).
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
      -- Satisfied by `Range<usize>::clone` (`Pin3ConFieldTotal`).
    (hopt64 : StdOptionEqU64)
      -- Satisfied by `Option<u64>::eq` (`R2LX8ValidPublic`).
    (hunwrap : StdResultUnwrapOrElseCircle)
      -- Satisfied by `Result::unwrap_or_else` at `sampler::circle_sample` (`R2LS57Sampler`).
    -- [Class 3: Real payment compilation & Stage 1–4 mask/guard invariants]
    (returned : I3.CompileReturn32 payment compiled)
      -- Satisfied by real `.S2` payment compilation (`I3.CompileReturn32`).
    (hst : I2.CompilationStorage compiled)
      -- Satisfied by `I2.compilation_storage` (`I2.i2_target`).
    (hframe23 : I3.MaskFrame23 noised_c1 compiled)
      -- Satisfied by `I3.mask_frame24` (`gm-r2lb4` Stage 4).
    (hframeCopy : I3.MaskFrameCopy27 noised_c1 compiled)
      -- Satisfied by `I3.mask_frame_copy27` (`gm-r2lb4` Stage 4).
    (hframePartial : I3.MaskFramePartial noised_c1 compiled)
      -- Satisfied by `I3.mask_frame_partial` (`CompilerRowPartialAgree23S7`, `gm-r2lb4` Stage 4).
    (hactive_masks : ActiveRowMasksReturned)
      -- Satisfied by `R2LGlueActiveRowMasks.dynamic_active_masks_match_pinned` (`gm-r2lb4`).
    -- [Class 4: Oracle `H` & Partner Stage 5–6 handoff relations]
    (H : Hash)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
      -- Satisfied by `R2LGlueStage14Clean.stage5_entry_relation_of_stage14` (`gm-r2lb4`).
    (h7 : Stage7Entry H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 a c0 store0 hist0 ready pad prior H_call n_pre helper
      (mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30
        val32 val34 eta)
      eta bytes15 backend2 tr15 columns dc initial_claim val val10 semSucc)
      -- Satisfied by Stage 6 accepted exit (`gm-r2ls57`).
    :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let d1 := PVSim.PreludeJoin.input a ready
    let tree1 := (eval H (treeCode x d1 18)).2
    let semStart := lastState3 tree1
    let semRun := (eval H (semanticCode x a c0 store0 ready semStart prior
        helper (Semantic.applyPadding pad)
        (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
    let jcall := call3 x hist0 H_call n_pre semRun
    let m4 : Material4 := ⟨x, 2, witness0, ready, semSucc⟩
    Stage7Outcome H payment compiled noised_c1 mask_only d_arr g_arr columns dc backend2
      val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      val val10 tr15 bytes15 initial_claim jcall semSucc m4 := by
  intro x d1 tree1 semStart semRun jcall m4
  have platform : I1.PlatformWord64 := R.toPlatform
  let pub := I3.publicOf32 payment compiled
  let c := mkPrefixChallenges val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28
    val30 val32 val34 eta
  let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
  let cols4_tup := (columns, dc, c, eta)
  obtain ⟨hcols4_eq, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    stage7_arith4_columns_and_initial_eq platform hst hEntry h7 m4 rfl
  change a4.columns (restrictMaterial4 m4) = cols4_tup at hcols4_eq
  unfold Stage7Outcome
  simp only []
  rw [hcols4_eq]
  have hsc_split := stage7_sumcheck_rounds_split R mapRow hmap hclone hco htz
    hopt64 hAny hPair hactive_masks returned hst
    hEntry hframe23 hframeCopy hframePartial h7
  rcases hsc_split with
    ⟨finalPoint, tr25, bytes24, hpole, hprove_err, hsc_cps, hsc_cut⟩ |
    ⟨pointF, runningF, tr25, bytes16, encs, hpole, hprove_ok, hsc_cps, hsc_cut,
      hsc_rows_len, hsc_rows_spec, halpha_len, hq4_arr10, cpF, hptF_q4, htr25, hb16_len, hb16_bytes⟩
  · -- Case 1: Round-9 `ActivePole` refusal
    have hcont_err : stage7EmittedCont pub columns dc backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        val val10 tr15 bytes15 initial_claim =
        ok (.Err r1_wire.Error.ActivePole, backend2) := by
      unfold stage7EmittedCont
      change (do
        let (r25, val37, bytes16') ←
          host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst tr15 bytes15
            initial_claim columns (pub, c, eta, dc)
        let cf22 ← core.result.Result.Insts.CoreOpsTry.branch r25
        match cf22 with
        | .Continue val38 =>
          buildHelperTail columns .S2 backend2
            val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
            val val10 val37 bytes16' val38
        | .Break residual =>
          let r26 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
          ok (r26, backend2)) = _
      rw [hprove_err]
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_ok, bind_ok]
    have hcont_cps : ∀ {A : Type} (next :
        (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        eval H (stage7ContProgram pub columns dc backend2
          val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
          val val10 tr15 bytes15 initial_claim next) =
        ((eval H (sumcheckCode a4 cols4_tup semSucc x 10 0 (initialCursor4 a4 cols4_tup semSucc))).1 ++
          (eval H (next (.Err r1_wire.Error.ActivePole, backend2))).1,
         (eval H (next (.Err r1_wire.Error.ActivePole, backend2))).2) := by
      intro A next
      unfold stage7ContProgram
      exact hsc_cps _
    have hsuf := suffixCode4_eval_of_cut_some a4 cols4_tup semSucc x jcall H (.extraMask 9) hsc_cut
    have hr4_eq : (match (eval H (sumcheckCode a4 cols4_tup semSucc x 10 0
        (initialCursor4 a4 cols4_tup semSucc))).2.cut with
      | some why => finishSum4 jcall
          (eval H (sumcheckCode a4 cols4_tup semSucc x 10 0
            (initialCursor4 a4 cols4_tup semSucc))).2 why
      | none => finishCircle4 jcall
          (eval H (sumcheckCode a4 cols4_tup semSucc x 10 0
            (initialCursor4 a4 cols4_tup semSucc))).2
          (eval H (circleCode a4 cols4_tup x
            (eval H (sumcheckCode a4 cols4_tup semSucc x 10 0
              (initialCursor4 a4 cols4_tup semSucc))).2.cursor)).2) =
        finishSum4 jcall
          (eval H (sumcheckCode a4 cols4_tup semSucc x 10 0
            (initialCursor4 a4 cols4_tup semSucc))).2 (.extraMask 9) := by
      rw [hsc_cut]
    exact Stage7OutcomeCore.activePole finalPoint hpole hcont_err hcont_cps
      (by rw [hr4_eq]; exact hsuf) hsc_cut hr4_eq
      (by rw [hr4_eq]; rfl) stages5to7_refusal_error_map.1
  · -- Sumcheck accepted → invoke `stage7_circle_tail_split` for rows 25–26 & circle split
    have htail := stage7_circle_tail_split R hunwrap H payment compiled hst
      noised_c1 mask_only d_arr g_arr h1_pad_arr c1_salts c2_salts domain messages0
      a c0 store0 hist0 witness0 ready pad prior H_call n_pre helper
      val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      bytes15 bytes16 backend2 tr15 tr25 columns dc initial_claim val val10 semSucc
      pointF runningF encs hEntry h7 hsc_rows_len hsc_rows_spec halpha_len hq4_arr10
      cpF hptF_q4 htr25 hb16_len hb16_bytes
    have hsuf := suffixCode4_eval_of_cut_none a4 cols4_tup semSucc x jcall H hsc_cut
    have hr4_eq : (match (eval H (sumcheckCode a4 cols4_tup semSucc x 10 0
        (initialCursor4 a4 cols4_tup semSucc))).2.cut with
      | some why => finishSum4 jcall
          (eval H (sumcheckCode a4 cols4_tup semSucc x 10 0
            (initialCursor4 a4 cols4_tup semSucc))).2 why
      | none => finishCircle4 jcall
          (eval H (sumcheckCode a4 cols4_tup semSucc x 10 0
            (initialCursor4 a4 cols4_tup semSucc))).2
          (eval H (circleCode a4 cols4_tup x
            (eval H (sumcheckCode a4 cols4_tup semSucc x 10 0
              (initialCursor4 a4 cols4_tup semSucc))).2.cursor)).2) =
        finishCircle4 jcall
          (eval H (sumcheckCode a4 cols4_tup semSucc x 10 0
            (initialCursor4 a4 cols4_tup semSucc))).2
          (eval H (circleCode a4 cols4_tup x
            (eval H (sumcheckCode a4 cols4_tup semSucc x 10 0
              (initialCursor4 a4 cols4_tup semSucc))).2.cursor)).2 := by
      rw [hsc_cut]
    rcases htail with
      ⟨htail_err, htail_cps, heqp, hm5_eq, hr4_cut⟩ |
      ⟨built, htail_ok, htail_cps, heqp, hm5_ne, hr4_cut, hhandoff⟩
    · -- Case 2: `EqualCirclePoints` refusal
      have hcont_err : stage7EmittedCont pub columns dc backend2
          val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
          val val10 tr15 bytes15 initial_claim =
          ok (.Err r1_wire.Error.EqualCirclePoints, backend2) := by
        unfold stage7EmittedCont
        change (do
          let (r25, val37, bytes16') ←
            host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst tr15 bytes15
              initial_claim columns (pub, c, eta, dc)
          let cf22 ← core.result.Result.Insts.CoreOpsTry.branch r25
          match cf22 with
          | .Continue val38 =>
            buildHelperTail columns .S2 backend2
              val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
              val val10 val37 bytes16' val38
          | .Break residual =>
            let r26 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
            ok (r26, backend2)) = _
        rw [hprove_ok]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok, htail_err]
      have hcont_cps : ∀ {A : Type} (next :
          (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
            prover.Backend Hash → Program Bytes State (Result A)),
          eval H (stage7ContProgram pub columns dc backend2
            val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
            val val10 tr15 bytes15 initial_claim next) =
          ((eval H (sumcheckCode a4 cols4_tup semSucc x 10 0 (initialCursor4 a4 cols4_tup semSucc))).1 ++
            (eval H (circleCode a4 cols4_tup x
              (eval H (sumcheckCode a4 cols4_tup semSucc x 10 0 (initialCursor4 a4 cols4_tup semSucc))).2.cursor)).1 ++
            (eval H (next (.Err r1_wire.Error.EqualCirclePoints, backend2))).1,
           (eval H (next (.Err r1_wire.Error.EqualCirclePoints, backend2))).2) := by
        intro A next
        unfold stage7ContProgram
        have h1 := hsc_cps (fun p =>
          match p.1 with
          | .Err e => next (.Err e, backend2)
          | .Ok val38 =>
            buildHelperTailProgram columns .S2 backend2
              val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
              val val10 p.2.1 p.2.2 val38 next)
        have h2 := htail_cps next
        rw [congrArg Prod.fst h2, congrArg Prod.snd h2] at h1
        rw [← List.append_assoc] at h1
        exact h1
      exact Stage7OutcomeCore.equalCirclePoints hcont_err hcont_cps
        (by rw [hr4_eq]; exact hsuf) hsc_cut heqp hm5_eq hr4_eq
        (by rw [hr4_eq]; exact hr4_cut) stages5to7_refusal_error_map.2.1
    · -- Case 3: `Accepted` (`built`, `backend2`, and `Stage5To7HandoffValues`)
      have hcont_ok : stage7EmittedCont pub columns dc backend2
          val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
          val val10 tr15 bytes15 initial_claim =
          ok (.Ok built, backend2) := by
        unfold stage7EmittedCont
        change (do
          let (r25, val37, bytes16') ←
            host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst tr15 bytes15
              initial_claim columns (pub, c, eta, dc)
          let cf22 ← core.result.Result.Insts.CoreOpsTry.branch r25
          match cf22 with
          | .Continue val38 =>
            buildHelperTail columns .S2 backend2
              val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
              val val10 val37 bytes16' val38
          | .Break residual =>
            let r26 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
            ok (r26, backend2)) = _
        rw [hprove_ok]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_ok, htail_ok]
      have hcont_cps : ∀ {A : Type} (next :
          (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
            prover.Backend Hash → Program Bytes State (Result A)),
          eval H (stage7ContProgram pub columns dc backend2
            val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
            val val10 tr15 bytes15 initial_claim next) =
          ((eval H (sumcheckCode a4 cols4_tup semSucc x 10 0 (initialCursor4 a4 cols4_tup semSucc))).1 ++
            (eval H (circleCode a4 cols4_tup x
              (eval H (sumcheckCode a4 cols4_tup semSucc x 10 0 (initialCursor4 a4 cols4_tup semSucc))).2.cursor)).1 ++
            (eval H (next (.Ok built, backend2))).1,
           (eval H (next (.Ok built, backend2))).2) := by
        intro A next
        unfold stage7ContProgram
        have h1 := hsc_cps (fun p =>
          match p.1 with
          | .Err e => next (.Err e, backend2)
          | .Ok val38 =>
            buildHelperTailProgram columns .S2 backend2
              val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
              val val10 p.2.1 p.2.2 val38 next)
        have h2 := htail_cps next
        rw [congrArg Prod.fst h2, congrArg Prod.snd h2] at h1
        rw [← List.append_assoc] at h1
        exact h1
      exact Stage7OutcomeCore.accepted built encs hcont_ok hcont_cps
        (by rw [hr4_eq]; exact hsuf) hsc_cut hsc_rows_len hsc_rows_spec
        heqp hm5_ne hr4_eq (by rw [hr4_eq]; exact hr4_cut)
        (fun opOpt => by rw [hr4_eq]; exact hhandoff opOpt)

#print axioms stage7_exec_forward

end PTOP.R2L.S7
end
