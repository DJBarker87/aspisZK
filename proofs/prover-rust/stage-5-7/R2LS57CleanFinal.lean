import R2LS57Stage6Entry
import R2LS7Exec
import R2LS57BuiltColumns

/-!
# Clean End-to-End Stages 5–7 Assembly Theorem (`R2LS57CleanFinal`)

Composes:
- `PTOP.R2L.S57.stage56_delivers_stage7_entry` (`R2LS57Stage6Entry`, Stages 5–6 forward execution
  delivering either a matched Stage 6 helper refusal or `PTOP.R2L.S7.Stage7Entry` + the exact
  continuation `stage7EmittedCont`), and
- `PTOP.R2L.S7.stage7_exec_forward` (`R2LS7Exec`, Stage 7 forward execution of the 10 folded
  sumcheck rounds and 2 circle rows for THIS run's concrete `enc`, `alpha`, `z0`, `z1`).

Result (`stages5to7_to_stage8_values_clean`):
- ZERO `hstage56`, ZERO `NoActivePole` hypothesis, ZERO read-equality / outcome / success
  hypotheses, ZERO free-variable model equations (every model object is defined BY DEFINITION).
- For every oracle `H`, the emitted `host_semantic.build_with_material` either returns one of the
  four matched refusals (Stage 6 helper `ActivePole`, Stage 6 helper `Public`, Stage 7 round-9
  `ActivePole` on `¬ Pin3Con.NoActivePole`, Stage 7 `EqualCirclePoints` on `m5.z0 = m5.z1`) with
  the model's exact outcome and `prover.semantic_error`, OR returns `(built, backend2)` satisfying
  ALL 12 fields of `Stage5To7HandoffValues` (= fields 6 to 17 of `PTOP.R2L.S8.Stage7To8Values`)
  for the SAME run's `m5`, `circ.2.state`, `o`, `columnsModel`, and `payload`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

noncomputable section
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.ConsumerBridge
open PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Facts
open PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.X8 PTOP.R2L.S7

/-! ## 1. Five-Way End-to-End Stages 5–7 Outcome (`Stages5To7CleanOutcome`) -/

/-- Exact five-way outcome of running the emitted `host_semantic.build_with_material` through
Stages 5, 6, and 7 against the model run defined by `(payment, compiled, noised_c1, mask_only,
d_arr, g_arr, h1_pad_arr, c1_salts, c2_salts, domain, messages0, witness0, ready, semRun, jcall,
H)`. Every refusal is matched to the model's exact refusal and `prover.semantic_error`; the
accepted case delivers `(built, backend2)` satisfying ALL 12 fields of `Stage5To7HandoffValues`
(fields 6–17 of `PTOP.R2L.S8.Stage7To8Values`) for THIS run. -/
inductive Stages5To7CleanOutcome
    (H : Hash)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec WideLane)
    (witness0 : Witness) (ready : Ready)
    (semRun : Semantic.Run)
    (jcall : JointCall SRun) : Prop where
  | helperActivePole (backend1 : prover.Backend Hash) :
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
        ok (.Err r1_wire.Error.ActivePole, backend1) →
      semRun.outcome = .stopped (.helper .activePole) →
      prover.semantic_error r1_wire.Error.ActivePole = ok verifier.Error.Rejected →
      Stages5To7CleanOutcome H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        c1_salts c2_salts domain messages0 witness0 ready semRun jcall
  | helperPublicError (backend1 : prover.Backend Hash) :
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
        ok (.Err r1_wire.Error.Public, backend1) →
      semRun.outcome = .stopped (.helper .publicError) →
      prover.semantic_error r1_wire.Error.Public = ok verifier.Error.Semantic →
      Stages5To7CleanOutcome H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        c1_salts c2_salts domain messages0 witness0 ready semRun jcall
  | sumcheckActivePole
      (backend2 : prover.Backend Hash)
      (semSucc : Semantic.Success)
      (finalPoint : Array aspis_core.field.QM31 10#usize) :
      semRun.outcome = .success semSucc →
      ¬ Pin3Con.NoActivePole finalPoint →
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
        ok (.Err r1_wire.Error.ActivePole, backend2) →
      (let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
       let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
       let m4 : Material4 := ⟨x, 2, witness0, ready, semSucc⟩
       let cols4 := a4.columns (restrictMaterial4 m4)
       let sc := eval H (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))
       let r4 := finishSum4 jcall sc.2 (.extraMask 9)
       eval H (suffixCode4 a4 cols4 semSucc x jcall) = (sc.1, r4) ∧
       sc.2.cut = some (.extraMask 9) ∧
       r4.cut = .sumcheck (.extraMask 9)) →
      prover.semantic_error r1_wire.Error.ActivePole = ok verifier.Error.Rejected →
      Stages5To7CleanOutcome H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        c1_salts c2_salts domain messages0 witness0 ready semRun jcall
  | equalCirclePoints
      (backend2 : prover.Backend Hash)
      (semSucc : Semantic.Success) :
      semRun.outcome = .success semSucc →
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
        ok (.Err r1_wire.Error.EqualCirclePoints, backend2) →
      (let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
       let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
       let m4 : Material4 := ⟨x, 2, witness0, ready, semSucc⟩
       let cols4 := a4.columns (restrictMaterial4 m4)
       let sc := eval H (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))
       let circ := eval H (circleCode a4 cols4 x sc.2.cursor)
       let r4 := finishCircle4 jcall sc.2 circ.2
       let m5 : Material5 := ⟨m4, sc.2.cursor.alpha, circ.2.z0, circ.2.z1⟩
       eval H (suffixCode4 a4 cols4 semSucc x jcall) = (sc.1 ++ circ.1, r4) ∧
       sc.2.cut = none ∧
       circ.2.equalPoints = true ∧
       m5.z0 = m5.z1 ∧
       r4.cut = .equalCirclePoints) →
      prover.semantic_error r1_wire.Error.EqualCirclePoints = ok verifier.Error.Rejected →
      Stages5To7CleanOutcome H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        c1_salts c2_salts domain messages0 witness0 ready semRun jcall
  | accepted
      (built : host_semantic.BuiltSemantics Hash)
      (backend2 : prover.Backend Hash)
      (semSucc : Semantic.Success)
      (encs : Fin 10 → alloc.vec.Vec U8) :
      semRun.outcome = .success semSucc →
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
        ok (.Ok built, backend2) →
      (let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
       let a4 := s57Arith4 payment compiled noised_c1 mask_only d_arr g_arr
       let m4 : Material4 := ⟨x, 2, witness0, ready, semSucc⟩
       let cols4 := a4.columns (restrictMaterial4 m4)
       let sc := eval H (sumcheckCode a4 cols4 semSucc x 10 0 (initialCursor4 a4 cols4 semSucc))
       let circ := eval H (circleCode a4 cols4 x sc.2.cursor)
       let r4 := finishCircle4 jcall sc.2 circ.2
       let m5 : Material5 := ⟨m4, sc.2.cursor.alpha, circ.2.z0, circ.2.z1⟩
       let columnsModel : Fin 29 → Fin 1024 → E5 :=
         s57ColumnsModel noised_c1 mask_only d_arr g_arr semSucc.helper
       eval H (suffixCode4 a4 cols4 semSucc x jcall) = (sc.1 ++ circ.1, r4) ∧
       sc.2.cut = none ∧
       sc.2.rows.length = 10 ∧
       (∀ i : Fin 10, ∃ rk : Row4,
         sc.2.rows[i.val]? = some rk ∧
         rk.row = 15 + i.val ∧
         rk.tag = 2 ∧
         rk.payload = (encs i).val.map sourceByte ∧
         (encs i).val.length = 896) ∧
       circ.2.equalPoints = false ∧
       m5.z0 ≠ m5.z1 ∧
       r4.cut = .success ∧
       (∀ opOpt : Option OpeningResult6,
         let o : Result6 := ⟨r4, opOpt⟩
         let c2Root := rootData8 o.priorResult.priorCall.privateRun.events .C2
         let payload := s57SemanticPayloadOf c2Root (s57PriorRecords o)
         Stage5To7HandoffValues built backend2 m5 circ.2.state o columnsModel payload) ∧
       backend2.domain = domain ∧
       (∀ c, backend2.c1 = some c → ∀ w ∈ c.words.val,
         match w with
         | host_commitment.Word.Base v => v.val.length = 2 ^ 20
         | host_commitment.Word.Secure v => v.val.length = 2 ^ 20) ∧
       (∀ c, backend2.c2 = some c → ∀ w ∈ c.words.val,
         match w with
         | host_commitment.Word.Base v => v.val.length = 2 ^ 20
         | host_commitment.Word.Secure v => v.val.length = 2 ^ 20)) →
      ColumnsH1Balanced built.columns →
      Stages5To7CleanOutcome H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        c1_salts c2_salts domain messages0 witness0 ready semRun jcall

/-! ## 2. Clean Final Assembly Theorem (`stages5to7_to_stage8_values_clean`) -/

attribute [local irreducible] treeCode Semantic.tree semanticCode Semantic.rows
  PModel.foldRow Semantic.root eval call3 lastState3
  s57HelperExact s57EncodeC2 s57MaskSum s57Arith4 sumcheckCode circleCode suffixCode4

/-- **Clean Stages 5–7 to Stage 8 Values Theorem (`stages5to7_to_stage8_values_clean`)**.

For every oracle `H`, starting from `Stage5EntryRelation` and the Stage 1–4 partner facts,
the emitted `host_semantic.build_with_material` runs Stages 5, 6, and 7 forward and either
returns one of the four matched refusals (Stage 6 helper `ActivePole`, Stage 6 helper `Public`,
Stage 7 round-9 `ActivePole` on `¬ Pin3Con.NoActivePole`, Stage 7 `EqualCirclePoints` on
`m5.z0 = m5.z1`) with the model's exact outcome, OR returns `(built, backend2)` satisfying ALL 12
fields of `Stage5To7HandoffValues` (= fields 6 to 17 of `PTOP.R2L.S8.Stage7To8Values`) for the
SAME run's `m5`, `circ.2.state`, `o`, `columnsModel`, and `payload`.

Every hypothesis is annotated with its class and the exact existing object/theorem that satisfies
it for a real `.S2` payment. -/
theorem stages5to7_to_stage8_values_clean
    -- [Class 1: Adopted 64-bit Rust standard library rows]
    (guard2 : GuardLibraryRows2)
      -- Satisfied by 64-bit Rust stdlib (`R2LGuards2CallSites.GuardLibraryRows2`).
    (mapRow : I3.StdArrayMapPointwise19)
      -- Satisfied by `[T; N]::map` (`I3`).
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
      -- Satisfied by `Vec::try_reserve_exact` for 72 active rows (`I2`).
    (hco : I3.StdU16CountOnesAdopted16Nov)
      -- Satisfied by `u16::count_ones` (`I3`).
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
      -- Satisfied by `u16::trailing_zeros` (`I3`).
    (hAny : StdIteratorAnyRangeUsize)
      -- Satisfied by `AspisContracts.CoreIteratorAny.rangeUsizeProver`.
    (hPair : StdPairEqUsize)
      -- Satisfied by `AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver`.
    -- [Class 2: Named monomorphic Rust standard library contracts]
    (sortTotal : GlueSortUnstableU16Total)
      -- Satisfied by `[u16]::sort_unstable` (`R2LGlueActiveRowMasks`).
    (dedupTotal : GlueVecDedupU16Total)
      -- Satisfied by `Vec<u16>::dedup` (`R2LGlueActiveRowMasks`).
    (hmap : Pin3Con.StdArrayMapTotal)
      -- Satisfied by `core::array::map` (`Pin3ConFieldTotal`).
    (hclone : Pin3Con.StdRangeCloneUsizeTotal)
      -- Satisfied by `Range<usize>::clone` (`Pin3ConFieldTotal`).
    (hopt64 : StdOptionEqU64)
      -- Satisfied by `Option<u64>::eq` (`R2LX8ValidPublic`).
    (hunwrap : StdResultUnwrapOrElseCircle)
      -- Satisfied by `Result::unwrap_or_else` at `sampler::circle_sample` (`R2LS57Sampler`).
    -- [Class 3: Finite allocation fact]
    (hAlloc : NativeAllocationSuccess Stage57AllocationRequirements)
      -- Satisfied by host RAM for finite Stage 5–6 `try_reserve_exact` calls (`R2LS57Stage5Exec`,
      -- same class as `R2LX8Settled.Stage8AllocationRequirements`).
    -- [Class 4: Payment compilation (`CompileReturn32` and `CompilationStorage`)]
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
      -- Satisfied by real `.S2` payment compilation (`I3.CompileReturn32`).
    (hst : I2.CompilationStorage compiled)
      -- Satisfied by `I2.compilation_storage` (`I2.i2_target`).
    -- [Class 5: Partner Stage 1–4 facts about the real values (`gm-r2lb4` & `I3`) and oracle `H`]
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec WideLane)
    (ready : Ready) (pad : Semantic.Padding)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
      -- Satisfied by `R2LGlueStage14Clean.stage5_entry_relation_of_stage14` (`gm-r2lb4`).
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
      -- Satisfied by `host_commitment.EncodingDomain.new = ok (.Ok domain)`
      -- (`Stage4AllocSuccess.domain_new`, `gm-r2lb4`).
    (hpad_active : ∀ i : Fin 1024, pad.active i = decide (i.val ∈ forestActiveNatSet))
      -- Satisfied by the pool-v1 pair-forest active-row table of `pad` (`gm-r2lb4` Stage 3).
    (hframe23 : I3.MaskFrame23 noised_c1 compiled)
      -- Satisfied by `I3.mask_frame24` (`gm-r2lb4` Stage 4).
    (hframeCopy : I3.MaskFrameCopy27 noised_c1 compiled)
      -- Satisfied by `I3.mask_frame_copy27` (`gm-r2lb4` Stage 4).
    (hframePartial : I3.MaskFramePartial noised_c1 compiled)
      -- Satisfied by `I3.mask_frame_partial` (`CompilerRowPartialAgree23S7`, `gm-r2lb4` Stage 4).
    (hactive_masks : ActiveRowMasksReturned)
      -- Satisfied by `R2LGlueActiveRowMasks.dynamic_active_masks_match_pinned` (`gm-r2lb4`).
    (H H_call : Hash) (a : Nat) (c0 : Coins) (store0 : Store) (hist0 : History) (witness0 : Witness)
    (pre : List ExtraFrame) :
    let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let d1 := PVSim.PreludeJoin.input a ready
    let tree1 := (eval H (treeCode x d1 18)).2
    let semStart := lastState3 tree1
    let prior := pre.map EEvent.read ++
      tree1.events.map (fun e => .structured (relocate pre.length e))
    let semRun := (eval H (semanticCode x a c0 store0 ready semStart prior
        (s57HelperExact payment compiled) (Semantic.applyPadding pad)
        (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
    let jcall := call3 x hist0 H_call pre.length semRun
    Stages5To7CleanOutcome H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 witness0 ready semRun jcall := by
  dsimp only
  have h56 := stage56_delivers_stage7_entry
    guard2 reserve72 sortTotal dedupTotal hAlloc
    payment compiled hcomp hst noised_c1 mask_only d_arr g_arr h1_pad_arr
    c1_salts c2_salts domain hdom_xy messages0 ready pad hEntry hpad_active
    H H_call a c0 store0 hist0 pre
  dsimp only at h56
  cases h56 with
  | helperActivePole backend1 hbuild hout herr =>
    exact Stages5To7CleanOutcome.helperActivePole backend1 hbuild hout herr
  | helperPublicError backend1 hbuild hout herr =>
    exact Stages5To7CleanOutcome.helperPublicError backend1 hbuild hout herr
  | accepted val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      bytes15 backend2 tr15 columns dc initial_claim val val10 semSucc hbuild h7 hc1w hc2w hbal =>
    have h7out := stage7_exec_forward (witness0 := witness0)
      guard2 mapRow hco htz hAny hPair
      hmap hclone hopt64 hunwrap hcomp hst hframe23 hframeCopy hframePartial hactive_masks
      H hEntry h7
    dsimp only [Stage7Outcome] at h7out
    cases h7out with
    | activePole finalPoint hpole hcont _ hsf hcut hr4 hr4cut herr =>
      rw [← hbuild] at hcont
      refine Stages5To7CleanOutcome.sumcheckActivePole backend2 semSucc finalPoint
        h7.sem_accepted hpole hcont ?_ herr
      dsimp only
      rw [← hr4]
      exact ⟨hsf, hcut, hr4cut⟩
    | equalCirclePoints hcont _ hsf hcut heq hz hr4 hr4cut herr =>
      rw [← hbuild] at hcont
      refine Stages5To7CleanOutcome.equalCirclePoints backend2 semSucc
        h7.sem_accepted hcont ?_ herr
      dsimp only
      rw [← hr4]
      exact ⟨hsf, hcut, heq, hz, hr4cut⟩
    | accepted built encs hcont _ hsf hcut hrows_len hrows_spec heq hz hr4 hr4cut hvals =>
      have hbcols := (stage7EmittedCont_ok_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcont).1
      rw [← hbuild] at hcont
      refine Stages5To7CleanOutcome.accepted built backend2 semSucc encs
        h7.sem_accepted hcont ?_ (by rw [hbcols]; exact hbal)
      dsimp only
      rw [← hr4]
      exact ⟨hsf, hcut, hrows_len, hrows_spec, heq, hz, hr4cut, hvals, h7.backend2_domain, hc1w, hc2w⟩

#print axioms stages5to7_to_stage8_values_clean

end PTOP.R2L.S57
end
