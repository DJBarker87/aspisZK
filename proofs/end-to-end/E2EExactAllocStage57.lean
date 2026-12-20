import E2EExactAllocStage57Core
import R2LS57CleanFinal
import R2LGlueStage5Entry
import R2LRepairCallbacksA1

/-!
# E2EExactAllocStage57 — Exact-Size Stage 5–7 Assembly, Entry Relation, and C2 Callback

Re-proves the Stage 5–7 top-level theorems under `NativeAllocationSuccess Stage57ExactAllocRequirements`:
1. `stage56_exec_forward_exact` & `stage56_delivers_stage7_entry_exact`
2. `stages5to7_to_stage8_values_clean_exact`
3. `stage5_entry_relation_of_payment_exact`
4. `s57EncodeC2_eq_encodeC223_exact`

Zero `sorry`, zero `native_decide`, zero new `axiom`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

noncomputable section
namespace AspisE2E.ExactAlloc

open scoped BigOperators Classical
open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_forest_hiding
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_forest_semantic_oracle
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Causal PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.ConsumerBridge
open PTOP PTOP.R2L PTOP.R2L.C PTOP.R2L.Gm PTOP.R2L.B3 PTOP.R2L.Stages PTOP.R2L.Facts
open PTOP.R2L.Glue PTOP.R2L.Model PTOP.R2L.X8 PTOP.R2L.S57 PTOP.R2L.S7 PTOP.R2L.Repair
open PTOP.R2L.Material PTOP.Satisfier PTOP.Satisfier.Native PTOP.ProtocolRecords
open PTOP.EarlyRows PTOP.TraceModelP PTOP.TracePhysP PTOP.TracePhysLayoutP
open PTOP.ComposeArithmetic18P PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.LateRowsPivot PTOP.LinkModel PTOP.LinkModelPivot PTOP.AspisPrivacyCertificate50P

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited (Array aspis_core.field.wide_exact.WideExact 1024#usize) :=
  ⟨Array.repeat 1024#usize aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited host_commitment.Word :=
  ⟨host_commitment.Word.Base (alloc.vec.Vec.new aspis_core.field.M31)⟩

section Stage56ExecExact
attribute [local irreducible] treeCode Semantic.tree semanticCode Semantic.rows
  PModel.foldRow Semantic.root

private theorem qm31_getElem!_inst_eq (_platform : I1.PlatformWord64)
    {I1 I2 : Inhabited aspis_core.field.QM31}
    (arr : Array aspis_core.field.QM31 1024#usize) (r : Nat) (hr : r < 1024) :
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31
      (fun l i => i < l.length) List.instGetElem?NatLtLength I1 arr.val r =
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31
      (fun l i => i < l.length) List.instGetElem?NatLtLength I2 arr.val r := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have hlt : r < arr.val.length := by have := arr.property; omega
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

private theorem canon_qm31_arr_transfer (platform : I1.PlatformWord64)
    {I1 I2 : Inhabited aspis_core.field.QM31}
    (arr : Array aspis_core.field.QM31 1024#usize)
    (h : ∀ r, r < 1024 → PVQM31.CanonQM31 (@getElem! (List aspis_core.field.QM31) Nat
      aspis_core.field.QM31 (fun l i => i < l.length) List.instGetElem?NatLtLength I1 arr.val r)) :
    ∀ r, r < 1024 → PVQM31.CanonQM31 (@getElem! (List aspis_core.field.QM31) Nat
      aspis_core.field.QM31 (fun l i => i < l.length) List.instGetElem?NatLtLength I2 arr.val r) := by
  intro r hr
  rw [← qm31_getElem!_inst_eq platform (I1 := I1) (I2 := I2) arr r hr]
  exact h r hr

private theorem stage6_scalar_step_nat (platform : I1.PlatformWord64) (H : Hash) (x : Public)
    (s : State) (row : U8) (rNat : Nat) (tagNat : Fin 256)
    (hr : row.val = rNat) (hrow : rNat ≤ 14) (htag : semanticRowTag rNat = tagNat)
    (p : Bytes) (bytes : alloc.vec.Vec U8) (payload : Slice U8) (commitments : prover.Backend Hash)
    (hlen : payload.val.length = (semanticRowSizeUsize rNat).val)
    (hpay : payload.val.map sourceByte = p)
    (h14 : rNat = 14 →
      ∃ (q : aspis_core.field.QM31) (bs : Array U8 32#usize),
        PVQM31.CanonQM31 q ∧
        aspis_core.field.wide_exact.WideExact.to_le_bytes
          { c0 := q, c1 := aspis_core.field.QM31.ZERO } = ok bs ∧
        payload.val = bs.val)
    (hfit : bytes.val.length + (5 + payload.val.length) ≤ Usize.max) :
    let z := Semantic.step x H s rNat tagNat p
    ∃ (chal : aspis_core.field.QM31) (bytes1 : alloc.vec.Vec U8),
      PVQM31.CanonQM31 chal ∧
      chal = q4ToQM31 z.value ∧
      bytes1.val.length = bytes.val.length + (5 + payload.val.length) ∧
      bytes1.val.map sourceByte = bytes.val.map sourceByte ++ framed4 tagNat p ∧
      ∀ {A : Type}
        (cont : aspis_core.field.QM31 → alloc.vec.Vec U8 → r1_wire.SemanticTranscript Hash →
          Program Bytes State (Result A))
        (next : (core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
          prover.Backend Hash → Program Bytes State (Result A)),
        let tr1 : r1_wire.SemanticTranscript Hash :=
          { state := sourceState z.state, hash := H, next_row := U8.wrapping_add row 1#u8 }
        (eval H (semanticScalarStepProgram bytes
          { state := sourceState s, hash := H, next_row := row } row payload commitments cont next)).2 =
          (eval H (cont chal bytes1 tr1)).2 := by
  subst hr; subst htag
  obtain ⟨chal, bytes1, hc, heq, hl, hm, hcps⟩ :=
    stage6_scalar_step_value platform H x s row hrow p bytes payload commitments hlen hpay h14 hfit
  exact ⟨chal, bytes1, hc, heq, hl, hm, fun cont next => (hcps cont next).2⟩


private theorem lastState3_treeCode_eq (x : Public) (H : Hash) (d1 : PModel.Input) :
    lastState3 (eval H (treeCode x d1 18)).2 =
      H (frameAddress x (.start (PModel.foldRow x H d1 18 0))) := by
  rw [treeCode_eval, lastState3_run]

private theorem semanticCode_stopped_helper (x : Public) (H : Hash) (a : Nat) (c0 : Coins)
    (store0 : Store) (ready : Ready) (semStart : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (why : Semantic.HelperError)
    (hhelp : helper (Semantic.step x H semStart 0 0 []).value
      (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).value = .error why) :
    (eval H (semanticCode x a c0 store0 ready semStart prior helper pad enc mask)).2.outcome =
      .stopped (.helper why) := by
  rw [semanticCode_eval]
  unfold semanticFrom3
  dsimp only
  rw [hhelp]

private theorem semanticCode_accepted_outcome (x : Public) (H : Hash) (a : Nat) (c0 : Coins)
    (store0 : Store) (ready : Ready) (semStart : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (raw hs : List Semantic.Q)
    (hhelp : helper (Semantic.step x H semStart 0 0 []).value
      (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).value = .ok raw)
    (hpad : pad raw = .ok hs) (hlen : hs.length = 1024) (hsum : Semantic.sum hs = Semantic.zero) :
    let z0 := Semantic.step x H semStart 0 0 []
    let z1 := Semantic.step x H z0.state 1 0 []
    let d2 := Semantic.c2Input a ready hs (fun _ => enc (restrictReady ready))
    let c2Root := Semantic.root x H d2 18
    let zRows := Semantic.rows x H (Semantic.payloads c2Root (mask (restrictReady ready) hs)) 2 13 z1.state
    (eval H (semanticCode x a c0 store0 ready semStart prior helper pad enc mask)).2.outcome =
      .success ⟨z0.value, z1.value, zRows.values, hs, c2Root, zRows.state, zRows.nextRow⟩ := by
  rw [semanticCode_eval]
  unfold semanticFrom3
  dsimp only
  rw [hhelp]; dsimp only
  rw [hpad]; dsimp only
  rw [ite_eq_right (not_not.mpr hlen), ite_eq_right (not_not.mpr hsum)]

private theorem semantic_rows_step_unfold (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes)
    (row n : Nat) (s : State) :
    let z := Semantic.step x H s row (p row).1 (p row).2
    let tail := Semantic.rows x H p (row + 1) n z.state
    (Semantic.rows x H p row (n + 1) s).values = z.value :: tail.values ∧
    (Semantic.rows x H p row (n + 1) s).state = tail.state := by
  constructor
  · conv_lhs => unfold Semantic.rows
  · conv_lhs => unfold Semantic.rows

private theorem semantic_rows_zero_unfold (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes)
    (row : Nat) (s : State) :
    (Semantic.rows x H p row 0 s).values = [] ∧
    (Semantic.rows x H p row 0 s).state = s := by
  unfold Semantic.rows
  exact ⟨rfl, rfl⟩

private theorem semantic_rows_13_unfold (x : Public) (H : Hash) (p : Nat → Fin 256 × Bytes)
    (s2 : State) :
    let z2  := Semantic.step x H s2       2  (p 2).1  (p 2).2
    let z3  := Semantic.step x H z2.state 3  (p 3).1  (p 3).2
    let z4  := Semantic.step x H z3.state 4  (p 4).1  (p 4).2
    let z5  := Semantic.step x H z4.state 5  (p 5).1  (p 5).2
    let z6  := Semantic.step x H z5.state 6  (p 6).1  (p 6).2
    let z7  := Semantic.step x H z6.state 7  (p 7).1  (p 7).2
    let z8  := Semantic.step x H z7.state 8  (p 8).1  (p 8).2
    let z9  := Semantic.step x H z8.state 9  (p 9).1  (p 9).2
    let z10 := Semantic.step x H z9.state 10 (p 10).1 (p 10).2
    let z11 := Semantic.step x H z10.state 11 (p 11).1 (p 11).2
    let z12 := Semantic.step x H z11.state 12 (p 12).1 (p 12).2
    let z13 := Semantic.step x H z12.state 13 (p 13).1 (p 13).2
    let z14 := Semantic.step x H z13.state 14 (p 14).1 (p 14).2
    let r := Semantic.rows x H p 2 13 s2
    r.values = [z2.value, z3.value, z4.value, z5.value, z6.value, z7.value, z8.value,
      z9.value, z10.value, z11.value, z12.value, z13.value, z14.value] ∧
    r.state = z14.state := by
  intro z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 r
  have h2  := semantic_rows_step_unfold x H p 2  12 s2
  have h3  := semantic_rows_step_unfold x H p 3  11 z2.state
  have h4  := semantic_rows_step_unfold x H p 4  10 z3.state
  have h5  := semantic_rows_step_unfold x H p 5  9  z4.state
  have h6  := semantic_rows_step_unfold x H p 6  8  z5.state
  have h7  := semantic_rows_step_unfold x H p 7  7  z6.state
  have h8  := semantic_rows_step_unfold x H p 8  6  z7.state
  have h9  := semantic_rows_step_unfold x H p 9  5  z8.state
  have h10 := semantic_rows_step_unfold x H p 10 4  z9.state
  have h11 := semantic_rows_step_unfold x H p 11 3  z10.state
  have h12 := semantic_rows_step_unfold x H p 12 2  z11.state
  have h13 := semantic_rows_step_unfold x H p 13 1  z12.state
  have h14 := semantic_rows_step_unfold x H p 14 0  z13.state
  have h15 := semantic_rows_zero_unfold x H p 15 z14.state
  dsimp only [z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, r] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ⊢
  constructor
  · rw [h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1, h12.1, h13.1, h14.1, h15.1]
  · rw [h2.2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2, h9.2, h10.2, h11.2, h12.2, h13.2, h14.2, h15.2]

private theorem s57_stage7_cont_eval_eq (H : Hash)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (columns : Array (alloc.vec.Vec aspis_core.field.QM31) 29#usize)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (backend2 : prover.Backend Hash)
    (val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta :
      aspis_core.field.QM31)
    (val val10 : Array U8 32#usize)
    (tr15 : r1_wire.SemanticTranscript Hash) (htr15 : tr15.hash = H)
    (bytes15 : alloc.vec.Vec U8)
    (initial_claim : aspis_core.field.QM31) :
    let c : aspis_core.state_only_prefix.r0.Challenges :=
      { lambda := val4, chi := val6, theta := val12
        zc := Array.make 10#usize
          [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32]
        mu := val34, eta := eta }
    (eval H (proveSumcheckProgram realComposeInst tr15 bytes15 initial_claim columns (pub, c, eta, dc)
      fun p =>
        match p.1 with
        | .Err e => .done (ok (.Err e, backend2))
        | .Ok val38 =>
          buildHelperTailProgram columns .S2 backend2
            val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
            val val10 p.2.1 p.2.2 val38 (fun out => .done (ok out)))).2 =
    (do
      let (r25, val37, bytes16) ←
        host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst
          tr15 bytes15 initial_claim columns (pub, c, eta, dc)
      let cf22 ← core.result.Result.Insts.CoreOpsTry.branch r25
      match cf22 with
      | core.ops.control_flow.ControlFlow.Continue val38 =>
        buildHelperTail columns .S2 backend2
          val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
          val val10 val37 bytes16 val38
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r26 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
        ok (r26, backend2)) := by
  intro c
  have h0 :
      Aeneas.Std.bind
        (do
          let (r25, val37, bytes16) ←
            host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst
              tr15 bytes15 initial_claim columns (pub, c, eta, dc)
          let cf22 ← core.result.Result.Insts.CoreOpsTry.branch r25
          match cf22 with
          | core.ops.control_flow.ControlFlow.Continue val38 =>
            buildHelperTail columns .S2 backend2
              val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
              val val10 val37 bytes16 val38
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r26 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
            ok (r26, backend2))
        (fun out => (eval H (.done (ok out))).2) =
      (eval H (proveSumcheckProgram realComposeInst tr15 bytes15 initial_claim columns (pub, c, eta, dc)
        fun p =>
          match p.1 with
          | .Err e => .done (ok (.Err e, backend2))
          | .Ok val38 =>
            buildHelperTailProgram columns .S2 backend2
              val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
              val val10 p.2.1 p.2.2 val38 (fun out => .done (ok out)))).2 := by
    refine (Std.bind_assoc _ _ _).trans ?_
    refine Eq.trans ?_
      (prove_sumcheck_source_program H realComposeInst tr15 htr15 bytes15 initial_claim columns
        (pub, c, eta, dc) _)
    apply effect_bind_returned_congr; rintro ⟨r25, val37, bytes16⟩ hsc
    have h37 : val37.hash = H :=
      prove_sumcheck_hash H realComposeInst tr15 htr15 bytes15 initial_claim columns
        (pub, c, eta, dc) (r25, val37, bytes16) hsc
    refine (Std.bind_assoc _ _ _).trans ?_
    cases r25 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_assoc, bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok val38 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      exact build_helper_tail_source_program H columns .S2 backend2 val4 val6 val12 val14 val16
        val18 val20 val22 val24 val26 val28 val30 val32 val34 eta val val10 val37 h37 bytes16
        val38 (fun out => .done (ok out))
  have h1 : ∀ r : Aeneas.Std.Result ((core.result.Result (host_semantic.BuiltSemantics Hash) r1_wire.Error) ×
      prover.Backend Hash), Aeneas.Std.bind r (fun out => (eval H (.done (ok out))).2) = r := by
    intro r
    exact Std.bind_pure r
  rw [h1] at h0
  exact h0.symm


/-- Kernel-safe symbolic inner proof of `stage56_exec_forward`: `c1Root`, `semStart`, `semRun`,
and `jcall` are opaque variables so the kernel never unfolds height-18 `treeCode` or `Semantic.tree`. -/
private theorem stage56_exec_forward_sym_exact
    (guard2 : GuardLibraryRows2)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (hAlloc : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
    (hst : I2.CompilationStorage compiled)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec WideLane)
    (ready : Ready) (pad : Semantic.Padding)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (hpad_active : ∀ i : Fin 1024, pad.active i = decide (i.val ∈ forestActiveNatSet))
    (H : Hash) (a : Nat)
    (c1Root semStart : State) (semRun : Semantic.Run) (jcall : JointCall SRun)
    (hsemStart_eq : semStart = H (frameAddress (Compile.sourcePublic (I3.publicOf32 payment compiled)) (.start c1Root)))
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (comm1 : host_commitment.Commitment)
    (backend1 : prover.Backend Hash)
    (bytes0 : alloc.vec.Vec U8)
    (hc1_from : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
        oracleDigest realBackendCommitments) (noised_c1, mask_only) = ok c1)
    (hb1_hash : backend1.hash = H)
    (hb1_dom : backend1.domain = domain)
    (hb1_var : backend1.variant = .S2)
    (hb1_c1 : backend1.c1 = some comm1)
    (hb1_c2salts : backend1.c2_salts = some c2_salts)
    (hb1_mlen : backend1.messages.val.length = 29)
    (hb1_015 : ∀ i, i < 16 → ∀ r, r < 1024 →
      (backend1.messages.val[i]!).val[r]! = wideExactOfM31 ((noised_c1.c1[i]!).val[r]!))
    (hb1_1625 : ∀ j, j < 10 → ∀ r, r < 1024 →
      (backend1.messages.val[16 + j]!).val[r]! = wideExactOfM31 ((mask_only[j]!).val[r]!))
    (hb1_28 : ∀ r, r < 1024 →
      (backend1.messages.val[28]!).val[r]! = wideExactOfQM31 (d_arr.val[r]!))
    (hcomm1_lanes : comm1.lanes.val = c1Lanes)
    (hcomm1_wlen : comm1.words.val.length = 27)
    (hcomm1_wok : ∀ w ∈ comm1.words.val,
      match w with
      | host_commitment.Word.Base v => v.val.length = 2 ^ 20
      | host_commitment.Word.Secure v => v.val.length = 2 ^ 20)
    (hcomm1_pay : ∀ u, u < 2 ^ 18 →
      fibreModelBytes (alloc.vec.Vec.deref comm1.words) (alloc.vec.Vec.deref comm1.lanes) u =
        ready.payload u)
    (hcomm1_salts : comm1.private_salts = some c1_salts)
    (hcomm1_tlen : comm1.tree.levels.val.length = 19)
    (hcomm1_tllen : ∀ lv, lv < 19 → (comm1.tree.levels.val[lv]!).val.length = 2 ^ (18 - lv))
    (hcomm1_tnode : ∀ lv, lv < 19 → ∀ j, j < 2 ^ (18 - lv) →
      (comm1.tree.levels.val[lv]!).val[j]! =
        sourceState (PModel.foldRow (Compile.sourcePublic (I3.publicOf32 payment compiled)) H
          (PVSim.PreludeJoin.input a ready) lv j))
    (hbytes0_val : bytes0.val = (sourceState c1Root).val)
    (hbuild_eq :
      let fnOnceInst :=
        host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
          oracleDigest realBackendCommitments
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
      (eval H
        (semanticScalarStepProgram bytes0
          { state := sourceState (H (frameAddress (Compile.sourcePublic (I3.publicOf32 payment compiled)) (.start c1Root))),
            hash := H, next_row := 0#u8 } 0#u8
          (Array.to_slice (Std.Array.empty Std.U8)) backend1
          (fun val4 bytes1 val3 =>
            semanticScalarStepProgram bytes1 val3 1#u8
              (Array.to_slice (Std.Array.empty Std.U8)) backend1
              (fun val6 bytes2 val5 =>
                resultProgram (fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (val4, val6))
                  fun r6 =>
                match r6 with
                | .Err e => .done (ok (.Err e, backend1))
                | .Ok val7 =>
                  let dm := alloc.vec.Vec.deref_mut val7
                  resultProgram
                    (apply_pool_v1_pair_forest_h1_padding_mask_v1 dm.1 (Array.to_slice h1_pad_arr)) fun p7 =>
                  resultProgram
                    (core.result.Result.map_err
                      (host_semantic.build_with_helper_mode.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
                        oracleDigest fnOnceInst realBackendCommitments) p7.1 ()) fun r8 =>
                  match r8 with
                  | .Err e => .done (ok (.Err e, backend1))
                  | .Ok _ =>
                    let h1_slice := alloc.vec.Vec.deref (dm.2 p7.2)
                    resultProgram
                      (core.array.TryFromSharedArraySlice.try_from 1024#usize h1_slice :
                        Result (core.result.Result (Array aspis_core.field.QM31 1024#usize)
                          core.array.TryFromSliceError)) fun r9 =>
                    resultProgram
                      (core.result.Result.map_err
                        (host_semantic.build_with_helper_mode.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
                          oracleDigest fnOnceInst realBackendCommitments) r9 ())
                      fun (r10 : core.result.Result (Array aspis_core.field.QM31 1024#usize) r1_wire.Error) =>
                    core.result.Result.casesOn r10
                      (fun val9 =>
                      resultProgram
                        (aspis_statement.state_only_semantic.state_only_copy_helper_sum
                          (Array.to_slice val9)) fun o =>
                      resultProgram
                        (match o with
                        | none => ok false
                        | some sum =>
                          aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq sum
                            aspis_core.field.QM31.ZERO) fun h1_zero =>
                      if h1_zero then
                        backendCommitC2Program backend1 (Array.make 2#usize [val9, g_arr]) fun pc2 =>
                        match pc2.1 with
                        | .Err e => .done (ok (.Err e, pc2.2))
                        | .Ok val10 =>
                          buildHelperScalarsProgram fnOnceInst (I3.publicOf32 payment compiled) c1 d_arr
                            g_arr .S2 pc2.2 val4 val6 (sourceState c1Root) val10 val9 bytes2 val5
                            (fun out => .done (ok out))
                      else .done (ok (.Err r1_wire.Error.Public, backend1)))
                      (fun e => .done (ok (.Err e, backend1))))
              (fun out => .done (ok out)))
          (fun out => .done (ok out)))).2)
    (hsem_stopped : ∀ why,
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let z0 := Semantic.step x H semStart 0 0 []
      let z1 := Semantic.step x H z0.state 1 0 []
      s57HelperExact payment compiled z0.value z1.value = .error why →
      semRun.outcome = .stopped (.helper why))
    (hsem_acc : ∀ raw hs,
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let z0 := Semantic.step x H semStart 0 0 []
      let z1 := Semantic.step x H z0.state 1 0 []
      let d2 := Semantic.c2Input a ready hs (fun _ => s57EncodeC2 domain messages0 g_arr (restrictReady ready))
      let c2Root := Semantic.root x H d2 18
      let zRows := Semantic.rows x H
        (Semantic.payloads c2Root (s57MaskSum noised_c1 mask_only d_arr g_arr (restrictReady ready) hs))
        2 13 z1.state
      s57HelperExact payment compiled z0.value z1.value = .ok raw →
      Semantic.applyPadding pad raw = .ok hs →
      hs.length = 1024 →
      Semantic.sum hs = Semantic.zero →
      semRun.outcome = .success ⟨z0.value, z1.value, zRows.values, hs, c2Root, zRows.state, zRows.nextRow⟩)
    (hdata8 : ∀ raw hs,
      let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let d1 := PVSim.PreludeJoin.input a ready
      let z0 := Semantic.step x H semStart 0 0 []
      let z1 := Semantic.step x H z0.state 1 0 []
      let d2 := Semantic.c2Input a ready hs (fun _ => s57EncodeC2 domain messages0 g_arr (restrictReady ready))
      let c2Root := Semantic.root x H d2 18
      s57HelperExact payment compiled z0.value z1.value = .ok raw →
      Semantic.applyPadding pad raw = .ok hs →
      hs.length = 1024 →
      Semantic.sum hs = Semantic.zero →
      (∀ u, u < 2 ^ 18 →
        leafData8 jcall.privateRun.events .C1 u =
          some (OpenedLeaf8.mk 0x71 (d1.payload u) (d1.salt u) (PModel.leafWord x H d1 u))) ∧
      (∀ lv, lv < 19 → ∀ i, i < 2 ^ (18 - lv) →
        nodeData8 jcall.privateRun.events .C1 lv i =
          some (iterNodeRow x H (PModel.leafWord x H d1) lv i)) ∧
      rootData8 jcall.privateRun.events .C1 = c1Root ∧
      (∀ u, u < 2 ^ 18 →
        leafData8 jcall.privateRun.events .C2 u =
          some (OpenedLeaf8.mk 0xf1 (d2.payload u) (d2.salt u) (PModel.leafWord x (Semantic.c2Hash H) d2 u))) ∧
      (∀ lv, lv < 19 → ∀ i, i < 2 ^ (18 - lv) →
        nodeData8 jcall.privateRun.events .C2 lv i =
          some (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2) lv i)) ∧
      rootData8 jcall.privateRun.events .C2 = c2Root) :
    Stage6ExecOutcome H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready semRun jcall := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  let x := Compile.sourcePublic (I3.publicOf32 payment compiled)
  let d1 := PVSim.PreludeJoin.input a ready
  have hbytes0_len : bytes0.val.length = 32 := by
    rw [hbytes0_val]
    have h32 : (32#usize).val = 32 := rfl
    simpa [h32] using (sourceState c1Root).property
  have hbytes0_map : bytes0.val.map sourceByte = bytes c1Root := by
    rw [hbytes0_val]; exact sourceState_bytes c1Root
  -- Step 1: Rows 0 and 1
  have hempty_len : (Array.to_slice (Std.Array.empty Std.U8)).val.length = 0 := rfl
  have hempty_map : (Array.to_slice (Std.Array.empty Std.U8)).val.map sourceByte = [] := rfl
  let z0 := Semantic.step x H semStart 0 0 []
  let z1 := Semantic.step x H z0.state 1 0 []
  obtain ⟨val4, bytes1, hval4_c, hval4_eq, hb1_len, hb1_map, hrow0_cps⟩ :=
    stage6_scalar_step_nat guard2.platform H x semStart 0#u8 0 0 rfl (by decide) rfl [] bytes0
      (Array.to_slice (Std.Array.empty Std.U8)) backend1
      (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
      (fun h => by cases h) (by rw [hbytes0_len, hempty_len]; omega)
  obtain ⟨val6, bytes2, hval6_c, hval6_eq, hb2_len, hb2_map, hrow1_cps⟩ :=
    stage6_scalar_step_nat guard2.platform H x z0.state 1#u8 1 0 rfl (by decide) rfl [] bytes1
      (Array.to_slice (Std.Array.empty Std.U8)) backend1
      (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
      (fun h => by cases h) (by rw [hb1_len, hbytes0_len, hempty_len]; omega)
  have hbuild_row2 :
      host_semantic.build_with_material oracleDigest realBackendCommitments
        (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
        (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
      (eval H (resultProgram
        ((host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
          oracleDigest realBackendCommitments).call_once (compiled, I3.publicOf32 payment compiled) (val4, val6))
        fun r6 =>
        match r6 with
        | .Err e => .done (ok (.Err e, backend1))
        | .Ok val7 =>
          let dm := alloc.vec.Vec.deref_mut val7
          resultProgram
            (apply_pool_v1_pair_forest_h1_padding_mask_v1 dm.1 (Array.to_slice h1_pad_arr)) fun p7 =>
          resultProgram
            (core.result.Result.map_err
              (host_semantic.build_with_helper_mode.closure_1.Insts.CoreOpsFunctionFnOnceTupleStateOnlyMaskBuildErrorError
                oracleDigest
                (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
                  oracleDigest realBackendCommitments)
                realBackendCommitments) p7.1 ()) fun r8 =>
          match r8 with
          | .Err e => .done (ok (.Err e, backend1))
          | .Ok _ =>
            let h1_slice := alloc.vec.Vec.deref (dm.2 p7.2)
            resultProgram
              (core.array.TryFromSharedArraySlice.try_from 1024#usize h1_slice :
                Result (core.result.Result (Array aspis_core.field.QM31 1024#usize)
                  core.array.TryFromSliceError)) fun r9 =>
            resultProgram
              (core.result.Result.map_err
                (host_semantic.build_with_helper_mode.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError
                  oracleDigest
                  (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
                    oracleDigest realBackendCommitments)
                  realBackendCommitments) r9 ())
              fun (r10 : core.result.Result (Array aspis_core.field.QM31 1024#usize) r1_wire.Error) =>
            core.result.Result.casesOn r10
              (fun val9 =>
              resultProgram
                (aspis_statement.state_only_semantic.state_only_copy_helper_sum (Array.to_slice val9)) fun o =>
              resultProgram
                (match o with
                | none => ok false
                | some sum =>
                  aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq sum
                    aspis_core.field.QM31.ZERO) fun h1_zero =>
              if h1_zero then
                backendCommitC2Program backend1 (Array.make 2#usize [val9, g_arr]) fun pc2 =>
                match pc2.1 with
                | .Err e => .done (ok (.Err e, pc2.2))
                | .Ok val10 =>
                  buildHelperScalarsProgram
                    (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
                      oracleDigest realBackendCommitments)
                    (I3.publicOf32 payment compiled) c1 d_arr g_arr .S2 pc2.2 val4 val6
                    (sourceState c1Root) val10 val9 bytes2
                    { state := sourceState z1.state, hash := H, next_row := 2#u8 }
                    (fun out => .done (ok out))
              else .done (ok (.Err r1_wire.Error.Public, backend1)))
              (fun e => .done (ok (.Err e, backend1))))).2 := by
    rw [hbuild_eq]
    dsimp only
    rw [← hsemStart_eq, hrow0_cps]
    have h01 : U8.wrapping_add 0#u8 1#u8 = 1#u8 := by decide
    have h12 : U8.wrapping_add 1#u8 1#u8 = 2#u8 := by decide
    rw [h01, hrow1_cps, h12]
  -- Step 2: Helper closure call
  obtain ⟨r6, hr6_ok, hr6_acc, hr6_err⟩ :=
    closure_1_call_once_total guard2.platform guard2.toTryReserveContents reserve72
      payment compiled hcomp val4 val6 hval4_c hval6_c
  have hq4_val4 : qm31ToQ4 val4 = z0.value := by rw [hval4_eq, qm31ToQ4_q4ToQM31]
  have hq4_val6 : qm31ToQ4 val6 = z1.value := by rw [hval6_eq, qm31ToQ4_q4ToQM31]
  rw [hr6_ok, result_program_ok] at hbuild_row2
  cases r6 with
  | Err e =>
    obtain ⟨rfl, hmod_err⟩ := hr6_err e rfl
    rw [hq4_val4, hq4_val6] at hmod_err
    exact Stage6ExecOutcome.helperPublicError backend1 hbuild_row2
      (hsem_stopped .publicError hmod_err) semantic_error_public
  | Ok val7 =>
    obtain ⟨hhelp_ok, hmod_help⟩ := hr6_acc val7 rfl
    rw [hq4_val4, hq4_val6] at hmod_help
    obtain ⟨hval7_len, hval7_canon⟩ :=
      helper_len_and_canon_of_build guard2.platform payment compiled hcomp val4 val6
        hval4_c hval6_c val7 hhelp_ok
    -- Step 3: Padding + deref + try_from 1024 + helper_sum == ZERO
    let dm := alloc.vec.Vec.deref_mut val7
    have hdm1_val : dm.1.val = val7.val := rfl
    obtain ⟨s6, hs6_ok, hs6_len, hs6_canon, hpad_eq⟩ :=
      apply_h1_padding_mask_total_and_eq guard2.platform guard2.toTryReserveContents reserve72
        sortTotal guard2.sortRow dedupTotal guard2.dedupRow
        hEntry hpad_active dm.1 (by rw [hdm1_val]; exact hval7_len)
        (by rw [hdm1_val]; exact hval7_canon)
    let h1_slice := alloc.vec.Vec.deref (dm.2 s6)
    have hs7_eq_s6 : h1_slice.val = s6.val := by
      simp only [h1_slice, dm, alloc.vec.Vec.deref, alloc.vec.Vec.deref_mut, Slice.from_val]
      try rfl
    obtain ⟨val9, hval9_ok, hval9_val⟩ := try_from_slice_1024_ok guard2.platform h1_slice
      (by rw [hs7_eq_s6]; exact hs6_len)
    have hval9_eq_s6 : val9.val = s6.val := hval9_val.trans hs7_eq_s6
    have hval9_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 val9.val[r]! := by
      intro r hr; rw [hval9_eq_s6]; exact hs6_canon r hr
    obtain ⟨hc1_len, _⟩ := c1_merged_shape_and_canon hEntry c1 hc1_from
    obtain ⟨columns, hcols_ok⟩ := semantic_columns_total guard2.platform c1 hc1_len val9 g_arr d_arr
    obtain ⟨_, hhelper_sum_ok, hzero_true⟩ := stage6_lane_sums_and_helper_sum_ok guard2.platform
      guard2.toTryReserveContents guard2.sortRow guard2.dedupRow hcomp
      val4 val6 hval4_c hval6_c val7 hhelp_ok dm.1 hdm1_val h1_pad_arr hEntry.h1_pad_canon
      s6 hs6_ok val9 hval9_eq_s6 hval9_canon c1 g_arr d_arr columns hcols_ok
    have hsum_zero : Semantic.sum (qm31ListToQ4 val9.val) = Semantic.zero :=
      semantic_sum_zero_of_helper_sum guard2.platform val9 hval9_canon hhelper_sum_ok
    have hhs_len : (qm31ListToQ4 val9.val).length = 1024 := by
      simp [qm31ListToQ4, hval9_eq_s6, hs6_len]
    have hpad_val9 : Semantic.applyPadding pad (qm31ListToQ4 val7.val) =
        .ok (qm31ListToQ4 val9.val) := by
      rw [hval9_eq_s6]; simpa [hdm1_val] using hpad_eq
    -- Step 4: C2 commitment
    obtain ⟨comm2, backend2, hb2_hash, hb2_dom, hb2_var, hb2_c1, hb2_c2, hb2_mlen, hb2_msgs,
      hcomm2_lanes, hcomm2_wlen, hcomm2_wok, hcomm2_pay, hcomm2_salts, hcomm2_tlen, hcomm2_tllen, hcomm2_tnode,
      hc2_cps⟩ :=
      stage6_c2_commit_step_exact guard2 hAlloc hdom_xy hEntry H a backend1 hb1_hash hb1_dom hb1_var
        hb1_c2salts hb1_mlen hb1_015 hb1_1625 hb1_28 val9 hval9_canon
    let hs := qm31ListToQ4 val9.val
    let d2 := Semantic.c2Input a ready hs (fun _ => s57EncodeC2 domain messages0 g_arr (restrictReady ready))
    let c2Root := Semantic.root x H d2 18
    -- Step 5: Columns shape, dc, mask_sum2, WideExact bytes
    obtain ⟨_, _, _, _, _, hcol_shape, hcol_canon, _⟩ :=
      stage5_columns_all_29_eq guard2.platform hst hEntry c1 val9 hval9_canon columns hc1_from hcols_ok
    have hi3_shape : I3.ColumnShape columns :=
      i3ColumnShape_of_stage5 guard2.platform columns hcol_shape hcol_canon
    obtain ⟨dc, hdc_ok, hdc_canon⟩ :=
      variant_s2_coefficients_canon guard2.platform d_arr
        (canon_qm31_arr_transfer guard2.platform d_arr hEntry.d_canon)
    obtain ⟨total, htotal⟩ := rows_mask_sum_total_ok guard2.platform columns hi3_shape
    obtain ⟨q0, hf0⟩ := side_fold_total_ok guard2.platform dc 0#usize (by decide)
    obtain ⟨q1, hm0⟩ := qm31_mul_m31_total_any q0 512#u32
    obtain ⟨s1, ha0⟩ := qm31_add_total_any total q1
    obtain ⟨q2, hf1⟩ := side_fold_total_ok guard2.platform dc 1#usize (by decide)
    obtain ⟨q3, hm1⟩ := qm31_mul_m31_total_any q2 512#u32
    obtain ⟨mask_sum2, ha1⟩ := qm31_add_total_any s1 q3
    have hms_canon : PVQM31.CanonQM31 mask_sum2 :=
      mask_sum2_canon guard2.platform columns hi3_shape dc hdc_canon
        total q0 q1 s1 q2 q3 mask_sum2 htotal hf0 hm0 ha0 hf1 hm1 ha1
    have hms_eq : qm31ToQ4 mask_sum2 = s57MaskSumOfHs noised_c1 mask_only d_arr g_arr hs :=
      stage6_mask_sum_eq_model guard2.platform noised_c1 mask_only c1 hc1_from val9 g_arr d_arr
        hval9_canon columns hcols_ok dc hdc_ok total q0 q1 s1 q2 q3 mask_sum2
        htotal hf0 hm0 ha0 hf1 hm1 ha1
    have hwe_ok : aspis_core.field.wide_exact.WideExact.from_qm31 mask_sum2 =
        ok { c0 := mask_sum2, c1 := aspis_core.field.QM31.ZERO } :=
      Pin3Con.wide_exact_from_qm31_canon mask_sum2 hms_canon
    let maskSum := s57MaskSum noised_c1 mask_only d_arr g_arr (restrictReady ready) hs
    have hms_eq' : qm31ToQ4 mask_sum2 = maskSum := hms_eq
    have hms_c0 : mask_sum2.c0.a.val = (maskSum 0).val := by
      rw [← hms_eq']; simp [qm31ToQ4, f4, Nat.mod_eq_of_lt hms_canon.1.1]
    have hms_c1 : mask_sum2.c0.b.val = (maskSum 1).val := by
      rw [← hms_eq']; simp [qm31ToQ4, f4, Nat.mod_eq_of_lt hms_canon.1.2]
    have hms_c2 : mask_sum2.c1.a.val = (maskSum 2).val := by
      rw [← hms_eq']; simp [qm31ToQ4, f4, Nat.mod_eq_of_lt hms_canon.2.1]
    have hms_c3 : mask_sum2.c1.b.val = (maskSum 3).val := by
      rw [← hms_eq']; simp [qm31ToQ4, f4, Nat.mod_eq_of_lt hms_canon.2.2]
    obtain ⟨weBytes, hwe_bytes_ok, hwe_bytes_map⟩ :=
      wide_exact_to_le_bytes_qm31 guard2.platform
        { c0 := mask_sum2, c1 := aspis_core.field.QM31.ZERO } maskSum
        hms_c0 hms_c1 hms_c2 hms_c3 rfl
    -- Step 6: Semantic rows 2..14
    let payFn := Semantic.payloads c2Root maskSum
    let z2  := Semantic.step x H z1.state  2  (payFn 2).1  (payFn 2).2
    let z3  := Semantic.step x H z2.state  3  (payFn 3).1  (payFn 3).2
    let z4  := Semantic.step x H z3.state  4  (payFn 4).1  (payFn 4).2
    let z5  := Semantic.step x H z4.state  5  (payFn 5).1  (payFn 5).2
    let z6  := Semantic.step x H z5.state  6  (payFn 6).1  (payFn 6).2
    let z7  := Semantic.step x H z6.state  7  (payFn 7).1  (payFn 7).2
    let z8  := Semantic.step x H z7.state  8  (payFn 8).1  (payFn 8).2
    let z9  := Semantic.step x H z8.state  9  (payFn 9).1  (payFn 9).2
    let z10 := Semantic.step x H z9.state  10 (payFn 10).1 (payFn 10).2
    let z11 := Semantic.step x H z10.state 11 (payFn 11).1 (payFn 11).2
    let z12 := Semantic.step x H z11.state 12 (payFn 12).1 (payFn 12).2
    let z13 := Semantic.step x H z12.state 13 (payFn 13).1 (payFn 13).2
    let z14 := Semantic.step x H z13.state 14 (payFn 14).1 (payFn 14).2
    have hsc2_len : (Array.to_slice (sourceState c2Root)).val.length = 32 := by
      have h32 : (32#usize).val = 32 := rfl
      simpa [Array.to_slice, h32] using (sourceState c2Root).property
    have hsc2_map : (Array.to_slice (sourceState c2Root)).val.map sourceByte = bytes c2Root := by
      simpa [Array.to_slice] using sourceState_bytes c2Root
    have hwe_len : (Array.to_slice weBytes).val.length = 32 := by
      have h32 : (32#usize).val = 32 := rfl
      simpa [Array.to_slice, h32] using weBytes.property
    have hwe_map : (Array.to_slice weBytes).val.map sourceByte = Semantic.wide maskSum := by
      simpa [Array.to_slice] using hwe_bytes_map
    obtain ⟨val12, bytes3, _, hv12_eq, hb3_len, hb3_map, hrow2_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z1.state 2#u8 2 (payFn 2).1 rfl (by decide) rfl (payFn 2).2 bytes2
        (Array.to_slice (sourceState c2Root)) backend2
        (by simp [hsc2_len, semanticRowSizeUsize, show (32#usize).val = 32 from rfl]) hsc2_map
        (fun h => by cases h) (by rw [hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val14, bytes4, _, hv14_eq, hb4_len, hb4_map, hrow3_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z2.state 3#u8 3 (payFn 3).1 rfl (by decide) rfl (payFn 3).2 bytes3
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val16, bytes5, _, hv16_eq, hb5_len, hb5_map, hrow4_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z3.state 4#u8 4 (payFn 4).1 rfl (by decide) rfl (payFn 4).2 bytes4
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val18, bytes6, _, hv18_eq, hb6_len, hb6_map, hrow5_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z4.state 5#u8 5 (payFn 5).1 rfl (by decide) rfl (payFn 5).2 bytes5
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val20, bytes7, _, hv20_eq, hb7_len, hb7_map, hrow6_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z5.state 6#u8 6 (payFn 6).1 rfl (by decide) rfl (payFn 6).2 bytes6
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val22, bytes8, _, hv22_eq, hb8_len, hb8_map, hrow7_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z6.state 7#u8 7 (payFn 7).1 rfl (by decide) rfl (payFn 7).2 bytes7
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val24, bytes9, _, hv24_eq, hb9_len, hb9_map, hrow8_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z7.state 8#u8 8 (payFn 8).1 rfl (by decide) rfl (payFn 8).2 bytes8
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val26, bytes10, _, hv26_eq, hb10_len, hb10_map, hrow9_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z8.state 9#u8 9 (payFn 9).1 rfl (by decide) rfl (payFn 9).2 bytes9
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb9_len, hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val28, bytes11, _, hv28_eq, hb11_len, hb11_map, hrow10_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z9.state 10#u8 10 (payFn 10).1 rfl (by decide) rfl (payFn 10).2 bytes10
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb10_len, hb9_len, hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val30, bytes12, _, hv30_eq, hb12_len, hb12_map, hrow11_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z10.state 11#u8 11 (payFn 11).1 rfl (by decide) rfl (payFn 11).2 bytes11
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb11_len, hb10_len, hb9_len, hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val32, bytes13, _, hv32_eq, hb13_len, hb13_map, hrow12_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z11.state 12#u8 12 (payFn 12).1 rfl (by decide) rfl (payFn 12).2 bytes12
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb12_len, hb11_len, hb10_len, hb9_len, hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨val34, bytes14, _, hv34_eq, hb14_len, hb14_map, hrow13_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z12.state 13#u8 13 (payFn 13).1 rfl (by decide) rfl (payFn 13).2 bytes13
        (Array.to_slice (Std.Array.empty Std.U8)) backend2
        (by simp [hempty_len, semanticRowSizeUsize, show (0#usize).val = 0 from rfl]) hempty_map
        (fun h => by cases h) (by rw [hb13_len, hb12_len, hb11_len, hb10_len, hb9_len, hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len]; omega)
    obtain ⟨eta, bytes15, _, heta_eq, _, hb15_map, hrow14_cps⟩ :=
      stage6_scalar_step_nat guard2.platform H x z13.state 14#u8 14 (payFn 14).1 rfl (by decide) rfl (payFn 14).2 bytes14
        (Array.to_slice weBytes) backend2
        (by simp [hwe_len, semanticRowSizeUsize, show (32#usize).val = 32 from rfl]) hwe_map
        (fun _ => ⟨mask_sum2, weBytes, hms_canon, hwe_bytes_ok, by simp [Array.to_slice]⟩)
        (by rw [hb14_len, hb13_len, hb12_len, hb11_len, hb10_len, hb9_len, hb8_len, hb7_len, hb6_len, hb5_len, hb4_len, hb3_len, hb2_len, hb1_len, hbytes0_len, hempty_len, hsc2_len, hwe_len]; omega)
    -- Step 7: Lower `hbuild_row2` to Stage 7 continuation
    let tr15 : r1_wire.SemanticTranscript Hash :=
      { state := sourceState z14.state, hash := H, next_row := 15#u8 }
    have hbuild_s7 :
        host_semantic.build_with_material oracleDigest realBackendCommitments
          (I3.publicOf32 payment compiled) compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
          (stage5Backend0 H domain messages0 c1_salts c2_salts) H .S2 =
        (do
          let c : aspis_core.state_only_prefix.r0.Challenges :=
            { lambda := val4, chi := val6, theta := val12
              zc := Array.make 10#usize
                [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32]
              mu := val34, eta := eta }
          let (r25, val37, bytes16) ←
            host_sumcheck.prove_sumcheck_folded oracleDigest realComposeInst
              tr15 bytes15 mask_sum2 columns (I3.publicOf32 payment compiled, c, eta, dc)
          let cf22 ← core.result.Result.Insts.CoreOpsTry.branch r25
          match cf22 with
          | core.ops.control_flow.ControlFlow.Continue val38 =>
            buildHelperTail columns .S2 backend2
              val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
              (sourceState c1Root) (sourceState c2Root) val37 bytes16 val38
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r26 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (host_semantic.BuiltSemantics Hash) (core.convert.FromSame r1_wire.Error) residual
            ok (r26, backend2)) := by
      rw [hbuild_row2]
      dsimp only
      rw [hs6_ok, result_program_ok]
      simp only [core.result.Result.map_err, result_program_ok]
      rw [hval9_ok, result_program_ok]
      simp only [core.result.Result.map_err, result_program_ok]
      rw [hhelper_sum_ok, result_program_ok]
      dsimp only
      rw [hzero_true, result_program_ok]
      simp only [↓reduceIte]
      rw [hc2_cps]
      dsimp only
      unfold buildHelperScalarsProgram
      have ha23 : U8.wrapping_add 2#u8 1#u8 = 3#u8 := by decide
      have ha34 : U8.wrapping_add 3#u8 1#u8 = 4#u8 := by decide
      have ha45 : U8.wrapping_add 4#u8 1#u8 = 5#u8 := by decide
      have ha56 : U8.wrapping_add 5#u8 1#u8 = 6#u8 := by decide
      have ha67 : U8.wrapping_add 6#u8 1#u8 = 7#u8 := by decide
      have ha78 : U8.wrapping_add 7#u8 1#u8 = 8#u8 := by decide
      have ha89 : U8.wrapping_add 8#u8 1#u8 = 9#u8 := by decide
      have ha910 : U8.wrapping_add 9#u8 1#u8 = 10#u8 := by decide
      have ha1011 : U8.wrapping_add 10#u8 1#u8 = 11#u8 := by decide
      have ha1112 : U8.wrapping_add 11#u8 1#u8 = 12#u8 := by decide
      have ha1213 : U8.wrapping_add 12#u8 1#u8 = 13#u8 := by decide
      have ha1314 : U8.wrapping_add 13#u8 1#u8 = 14#u8 := by decide
      have ha1415 : U8.wrapping_add 14#u8 1#u8 = 15#u8 := by decide
      rw [hrow2_cps, ha23, hrow3_cps, ha34, hrow4_cps, ha45, hrow5_cps, ha56,
          hrow6_cps, ha67, hrow7_cps, ha78, hrow8_cps, ha89, hrow9_cps, ha910,
          hrow10_cps, ha1011, hrow11_cps, ha1112, hrow12_cps, ha1213, hrow13_cps, ha1314]
      unfold buildHelperSumcheckProgram
      rw [hcols_ok, result_program_ok, hdc_ok, result_program_ok, htotal, result_program_ok,
          hf0, result_program_ok, hm0, result_program_ok, ha0, result_program_ok,
          hf1, result_program_ok, hm1, result_program_ok, ha1, result_program_ok,
          hwe_ok, result_program_ok, hwe_bytes_ok, result_program_ok,
          hrow14_cps, ha1415]
      exact s57_stage7_cont_eval_eq H (I3.publicOf32 payment compiled) columns dc backend2
        val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
        (sourceState c1Root) (sourceState c2Root) tr15 rfl bytes15 mask_sum2
    -- Step 8: Model outcome, `jcall` C1/C2 data8 readback, and `Stage7Entry` fields
    let zRows := Semantic.rows x H payFn 2 13 z1.state
    let semSucc : Semantic.Success :=
      ⟨z0.value, z1.value, zRows.values, hs, c2Root, zRows.state, zRows.nextRow⟩
    have hsem_ok : semRun.outcome = .success semSucc :=
      hsem_acc (qm31ListToQ4 val7.val) hs hmod_help hpad_val9 hhs_len hsum_zero
    have hrows13 := semantic_rows_13_unfold x H payFn z1.state
    have hchal_all :
        val4 = q4ToQM31 semSucc.lambda ∧
        val6 = q4ToQM31 semSucc.chi ∧
        val12 = q4ToQM31 (semSucc.later.getD 0 Semantic.zero) ∧
        (Array.make 10#usize [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32]).val =
          ((List.range 10).map fun i => q4ToQM31 (semSucc.later.getD (i + 1) Semantic.zero)) ∧
        val34 = q4ToQM31 (semSucc.later.getD 11 Semantic.zero) ∧
        eta = q4ToQM31 (semSucc.later.getD 12 Semantic.zero) := by
      have hlat : semSucc.later = [z2.value, z3.value, z4.value, z5.value, z6.value, z7.value,
          z8.value, z9.value, z10.value, z11.value, z12.value, z13.value, z14.value] := hrows13.1
      refine ⟨hval4_eq, hval6_eq, ?_, ?_, ?_, ?_⟩
      · rw [hlat]; exact hv12_eq
      · rw [hlat]
        change [val14, val16, val18, val20, val22, val24, val26, val28, val30, val32] = _
        have hr10 : List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
        rw [hr10]
        simp only [List.map_cons, List.map_nil, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some]
        rw [hv14_eq, hv16_eq, hv18_eq, hv20_eq, hv22_eq, hv24_eq, hv26_eq, hv28_eq, hv30_eq, hv32_eq]
      · rw [hlat]; exact hv34_eq
      · rw [hlat]; exact heta_eq
    have htr15_eq : tr15 = { state := sourceState semSucc.state, hash := H, next_row := 15#u8 } := by
      show ({ state := sourceState z14.state, hash := H, next_row := 15#u8 } :
        r1_wire.SemanticTranscript Hash) = _
      have hst_eq : semSucc.state = z14.state := hrows13.2
      rw [hst_eq]
    obtain ⟨hleaf1_d8, hnode1_d8, hroot1_d8, hleaf2_d8, hnode2_d8, hroot2_d8⟩ :=
      hdata8 (qm31ListToQ4 val7.val) hs hmod_help hpad_val9 hhs_len hsum_zero
    have hbytes15_eq :
        bytes15.val.map sourceByte =
          bytes c1Root ++
          framed4 0 [] ++ framed4 0 [] ++
          ((List.range 13).flatMap fun i =>
            framed4 (semanticRowTag (2 + i)) (Semantic.payloads c2Root maskSum (2 + i)).2) := by
      have hr13 : List.range 13 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] := by decide
      rw [hr13]
      rw [hb15_map, hb14_map, hb13_map, hb12_map, hb11_map, hb10_map, hb9_map, hb8_map,
          hb7_map, hb6_map, hb5_map, hb4_map, hb3_map, hb2_map, hb1_map, hbytes0_map]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
        payFn, semanticRowTag, Semantic.payloads, Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false]
    have hc1_match : CommitmentValuesMatch comm1 jcall.privateRun.events .C1 c1Lanes :=
      commitment_values_match_of_all_levels comm1 jcall.privateRun.events .C1 c1Lanes c1_salts
        (fun lv j => PModel.foldRow x H d1 lv j)
        hcomm1_lanes (by simpa [c1Lanes] using hcomm1_wlen)
        (fun u hu => by rw [hcomm1_pay u hu, hleaf1_d8 u hu]; rfl)
        hcomm1_salts hEntry.c1_salts_len
        (fun u hu => by rw [hleaf1_d8 u hu]; exact hEntry.c1_salts_eq u hu)
        hcomm1_tlen hcomm1_tllen hcomm1_tnode
        (fun lv hlv i hi => by
          rw [hnode1_d8 lv hlv i hi]
          exact (foldRow_eq_iterNodeRow_c1 x H d1 lv i).symm)
    have hc2_match : CommitmentValuesMatch comm2 jcall.privateRun.events .C2 c2Lanes :=
      commitment_values_match_of_all_levels comm2 jcall.privateRun.events .C2 c2Lanes c2_salts
        (iterNodeRow x H (PModel.leafWord x (Semantic.c2Hash H) d2))
        hcomm2_lanes (by simpa [c2Lanes] using hcomm2_wlen)
        (fun u hu => by rw [hcomm2_pay u hu, hleaf2_d8 u hu]; rfl)
        hcomm2_salts hEntry.c2_salts_len
        (fun u hu => by rw [hleaf2_d8 u hu]; exact hEntry.c2_salts_eq u hu)
        hcomm2_tlen hcomm2_tllen hcomm2_tnode
        (fun lv hlv i hi => by rw [hnode2_d8 lv hlv i hi]; rfl)
    refine Stage6ExecOutcome.accepted
      val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      bytes15 backend2 tr15 columns dc mask_sum2 (sourceState c1Root) (sourceState c2Root) semSucc
      hbuild_s7 hsem_ok hchal_all htr15_eq ?_ ?_ ?_ hdc_ok ?_ hb2_dom ⟨hb2_mlen, hb2_msgs⟩
      ⟨comm1, by rw [hb2_c1, hb1_c1], hc1_match, hcomm1_wok⟩
      ⟨comm2, hb2_c2, hc2_match, hcomm2_wok⟩
      (columnsH1Balanced_of guard2.platform c1 val9 g_arr d_arr columns hcols_ok hhelper_sum_ok)
    · dsimp only; rw [hroot1_d8, hroot2_d8]; exact hbytes15_eq
    · dsimp only; rw [hroot1_d8, hroot2_d8]; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨c1, val7, dm.1, s6, val9, hc1_from, hhelp_ok, hdm1_val, hs6_ok, hval9_eq_s6,
        hval9_canon, rfl, hcols_ok⟩
    · exact ⟨total, q0, q1, s1, q2, q3, htotal, hf0, hm0, ha0, hf1, hm1, ha1⟩

attribute [local irreducible] eval call3 lastState3 semanticScalarStepProgram
  buildHelperScalarsProgram backendCommitC2Program s57HelperExact s57EncodeC2 s57MaskSum in
/-- Master Stages 5–6 forward execution theorem: from `Stage5EntryRelation`, library rows,
`NativeAllocationSuccess Stage57ExactAllocRequirements`, `CompileReturn32`, and `CompilationStorage`,
runs `host_semantic.build_with_material` forward through all of Stage 5 and Stage 6 and delivers
either a matched Stage 6 helper refusal or the complete accepted Stage 6 → Stage 7 value handoff. -/
theorem stage56_exec_forward_exact
    -- [Class 1: Adopted 64-bit Rust stdlib rows]
    (guard2 : GuardLibraryRows2)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    -- [Class 2: Monomorphic Rust stdlib rows]
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    -- [Class 3: Finite Stage 5–6 allocation requirements]
    (hAlloc : NativeAllocationSuccess Stage57ExactAllocRequirements)
    -- [Class 4: Payment compilation]
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
    (hst : I2.CompilationStorage compiled)
    -- [Class 5: Stage 4 → 5 values & partner-proved facts]
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec WideLane)
    (ready : Ready) (pad : Semantic.Padding)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (hpad_active : ∀ i : Fin 1024, pad.active i = decide (i.val ∈ forestActiveNatSet))
    (H H_call : Hash) (a : Nat) (c0 : Coins) (store0 : Store) (hist0 : History)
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
    Stage6ExecOutcome H payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready semRun jcall := by
  dsimp only
  obtain ⟨c1, comm1, backend1, bytes0, hc1_from, hb1_hash, hb1_dom, hb1_var, hb1_c1, _,
    hb1_c2salts, hb1_mlen, hb1_015, hb1_1625, hb1_28, hcomm1_lanes, hcomm1_wlen, hcomm1_wok, hcomm1_pay,
    hcomm1_salts, hcomm1_tlen, hcomm1_tllen, hcomm1_tnode, hbytes0_val, hbuild_eq⟩ :=
    stage5_exec_forward_exact guard2.platform guard2 hAlloc payment compiled hcomp
      noised_c1 mask_only d_arr g_arr h1_pad_arr c1_salts c2_salts domain hdom_xy messages0
      ready pad hEntry H a
  dsimp only at hcomm1_tnode hbytes0_val hbuild_eq
  exact stage56_exec_forward_sym_exact guard2 reserve72 sortTotal dedupTotal
    hAlloc payment compiled hcomp hst noised_c1 mask_only d_arr g_arr h1_pad_arr c1_salts c2_salts
    domain hdom_xy messages0 ready pad hEntry hpad_active H a
    (PModel.foldRow (Compile.sourcePublic (I3.publicOf32 payment compiled)) H (PVSim.PreludeJoin.input a ready) 18 0)
    (lastState3 (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2)
    (eval H (semanticCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) a c0 store0 ready
      (lastState3 (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      (s57HelperExact payment compiled) (Semantic.applyPadding pad)
      (s57EncodeC2 domain messages0 g_arr)
      (s57MaskSum noised_c1 mask_only d_arr g_arr))).2
    (call3 (Compile.sourcePublic (I3.publicOf32 payment compiled)) hist0 H_call pre.length
      (eval H (semanticCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) a c0 store0 ready
        (lastState3 (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2)
        (pre.map EEvent.read ++ (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2.events.map
          (fun e => .structured (relocate pre.length e)))
        (s57HelperExact payment compiled) (Semantic.applyPadding pad)
        (s57EncodeC2 domain messages0 g_arr)
        (s57MaskSum noised_c1 mask_only d_arr g_arr))).2)
    (lastState3_treeCode_eq (Compile.sourcePublic (I3.publicOf32 payment compiled)) H (PVSim.PreludeJoin.input a ready))
    c1 comm1 backend1 bytes0 hc1_from hb1_hash hb1_dom hb1_var hb1_c1 hb1_c2salts hb1_mlen
    hb1_015 hb1_1625 hb1_28 hcomm1_lanes hcomm1_wlen hcomm1_wok hcomm1_pay hcomm1_salts hcomm1_tlen
    hcomm1_tllen hcomm1_tnode hbytes0_val hbuild_eq
    (fun why h => semanticCode_stopped_helper (Compile.sourcePublic (I3.publicOf32 payment compiled)) H a c0 store0 ready
      (lastState3 (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      (s57HelperExact payment compiled) (Semantic.applyPadding pad)
      (s57EncodeC2 domain messages0 g_arr) (s57MaskSum noised_c1 mask_only d_arr g_arr) why h)
    (fun raw hs h1 h2 h3 h4 => semanticCode_accepted_outcome (Compile.sourcePublic (I3.publicOf32 payment compiled)) H a c0 store0 ready
      (lastState3 (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode (Compile.sourcePublic (I3.publicOf32 payment compiled)) (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      (s57HelperExact payment compiled) (Semantic.applyPadding pad)
      (s57EncodeC2 domain messages0 g_arr) (s57MaskSum noised_c1 mask_only d_arr g_arr)
      raw hs h1 h2 h3 h4)
    (fun raw hs h1 h2 h3 h4 => jcall_c1_c2_data8_gen (Compile.sourcePublic (I3.publicOf32 payment compiled)) H H_call a c0 store0 hist0 ready pre
      (s57HelperExact payment compiled) (Semantic.applyPadding pad)
      (s57EncodeC2 domain messages0 g_arr) (s57MaskSum noised_c1 mask_only d_arr g_arr)
      raw hs h1 h2 h3 h4)


end Stage56ExecExact

section Stage56EntryExact
attribute [local irreducible] treeCode Semantic.tree semanticCode Semantic.rows
  PModel.foldRow Semantic.root eval call3 lastState3
  s57HelperExact s57EncodeC2 s57MaskSum

/-- Delivers `PTOP.R2L.S7.Stage7Entry` and `PTOP.R2L.S7.stage7EmittedCont` in the accepted case
(or a matched Stage 6 helper refusal) directly from `R2LS57Stage6Exec.stage56_exec_forward`. -/
theorem stage56_delivers_stage7_entry_exact
    (guard2 : GuardLibraryRows2)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (dedupTotal : GlueVecDedupU16Total)
    (hAlloc : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
    (hst : I2.CompilationStorage compiled)
    (noised_c1 : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr g_arr h1_pad_arr : Array aspis_core.field.QM31 1024#usize)
    (c1_salts c2_salts : host_commitment.PrivateSalts)
    (domain : host_commitment.EncodingDomain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec WideLane)
    (ready : Ready) (pad : Semantic.Padding)
    (hEntry : Stage5EntryRelation payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 ready pad)
    (hpad_active : ∀ i : Fin 1024, pad.active i = decide (i.val ∈ forestActiveNatSet))
    (H H_call : Hash) (a : Nat) (c0 : Coins) (store0 : Store) (hist0 : History)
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
    Stage56To7Outcome H H_call payment compiled noised_c1 mask_only d_arr g_arr h1_pad_arr
      c1_salts c2_salts domain messages0 a c0 store0 hist0 ready pad pre semRun := by
  dsimp only
  have h56 := stage56_exec_forward_exact guard2 reserve72
    sortTotal dedupTotal hAlloc payment compiled hcomp hst noised_c1 mask_only
    d_arr g_arr h1_pad_arr c1_salts c2_salts domain hdom_xy messages0 ready pad
    hEntry hpad_active H H_call a c0 store0 hist0 pre
  dsimp only at h56
  cases h56 with
  | helperActivePole backend1 hbuild hout herr =>
    exact Stage56To7Outcome.helperActivePole backend1 hbuild hout herr
  | helperPublicError backend1 hbuild hout herr =>
    exact Stage56To7Outcome.helperPublicError backend1 hbuild hout herr
  | accepted val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      bytes15 backend2 tr15 columns dc initial_claim val val10 semSucc
      hbuild hsem hchal htr15 hbytes15 hroots hcols hdc hinit hdom hmsgs hc1 hc2 hbal =>
    refine Stage56To7Outcome.accepted
      val4 val6 val12 val14 val16 val18 val20 val22 val24 val26 val28 val30 val32 val34 eta
      bytes15 backend2 tr15 columns dc initial_claim val val10 semSucc hbuild ?_
      (fun c hc => by obtain ⟨cc1, hcc1, _, hw1⟩ := hc1; rw [hcc1] at hc; injection hc with heq; subst heq; exact hw1)
      (fun c hc => by obtain ⟨cc2, hcc2, _, hw2⟩ := hc2; rw [hcc2] at hc; injection hc with heq; subst heq; exact hw2)
      hbal
    obtain ⟨c1, hv, s4, s6, h1, hc1_from, hhv, hs4, hs6, hh1, hh1_c, hq4, hsemc⟩ := hcols
    have hh1_c' : ∀ {I : Inhabited aspis_core.field.QM31} (r : Nat), r < 1024 →
        PVQM31.CanonQM31 (@getElem! (List aspis_core.field.QM31) Nat
          aspis_core.field.QM31 (fun l i => i < l.length) List.instGetElem?NatLtLength I h1.val r) := by
      intro I r hr
      have h1024 : (1024#usize).val = 1024 := rfl
      have hlt : r < h1.val.length := by have := h1.property; omega
      have hc := hh1_c r hr
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hc ⊢
      exact hc
    exact
      { sem_accepted := hsem
        prior_no_semantic := prior_no_semantic_of_prelude_tree1
          (Compile.sourcePublic (I3.publicOf32 payment compiled)) H (PVSim.PreludeJoin.input a ready) 18 pre
        challenges_eq := ⟨hchal.1, hchal.2.1, hchal.2.2.1, hchal.2.2.2.1, hchal.2.2.2.2.1, rfl,
          hchal.2.2.2.2.2⟩
        tr15_eq := htr15
        bytes15_eq := hbytes15
        roots_eq := hroots
        columns_built := ⟨c1, hv, s4, s6, h1, hc1_from, hhv, hs4, hs6, hh1, fun r hr => hh1_c' r hr, hq4, hsemc⟩
        dc_eq := hdc
        initial_claim_eq := hinit
        backend2_domain := hdom
        backend2_messages := hmsgs
        c1_values := ⟨hc1.choose, hc1.choose_spec.1, hc1.choose_spec.2.1⟩
        c2_values := ⟨hc2.choose, hc2.choose_spec.1, hc2.choose_spec.2.1⟩ }


end Stage56EntryExact

section Stage57CleanExact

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
theorem stages5to7_to_stage8_values_clean_exact
    -- [Class 1: Adopted 64-bit Rust standard library rows]
    (guard2 : GuardLibraryRows2)
      -- Satisfied by 64-bit Rust stdlib (`R2LGuards2CallSites.GuardLibraryRows2`).
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
      -- Satisfied by `Vec::try_reserve_exact` for 72 active rows (`I2`).
    (hco : I3.StdU16CountOnesAdopted16Nov)
      -- Satisfied by `u16::count_ones` (`I3`).
    (htz : I3.StdU16TrailingZerosAdopted16Nov)
      -- Satisfied by `u16::trailing_zeros` (`I3`).
    (hAny : StdIteratorAnyRangeUsize)
      -- Satisfied by `AspisContracts.CoreIteratorAny.rangeUsizeProver`.
    -- [Class 2: Named monomorphic Rust standard library contracts]
    (sortTotal : GlueSortUnstableU16Total)
      -- Satisfied by `[u16]::sort_unstable` (`R2LGlueActiveRowMasks`).
    (dedupTotal : GlueVecDedupU16Total)
      -- Satisfied by `Vec<u16>::dedup` (`R2LGlueActiveRowMasks`).
    -- [Class 3: Finite allocation fact]
    (hAlloc : NativeAllocationSuccess Stage57ExactAllocRequirements)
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
  have h56 := stage56_delivers_stage7_entry_exact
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
      guard2 hco htz hAny
      hcomp hst hframe23 hframeCopy hframePartial hactive_masks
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


end Stage57CleanExact

section GlueStage5EntryExact

private theorem getElem!_eq_getElem_any_g5 {α : Type} {I : Inhabited α} (l : List α) {i : Nat}
    (hi : i < l.length) :
    @getElem! (List α) Nat α (fun l i => i < l.length) List.instGetElem?NatLtLength I l i =
      l[i]'hi := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-! ## 2. Headline Theorem: `stage5_entry_relation_of_payment` -/

/-- **Complete Stage 5 Entry Relation & Model Alignment for a Compiled Payment**:
For every `(H, payment, compiled, store, sec)` with accepted streams `(ms, ds)`, constructs
`(ready, pad)` directly from the model prelude (`finiteReady`, `eraseEncoder`, `encoderC123`,
`padding23`) with **zero hypothesis about `ready` or `pad`**, and proves:
1. `PTOP.R2L.S57.Stage5EntryRelation` (including `h1_pad_matches`, `h1_pad_active_zero`,
   `h1_pad_inactive_sum_zero`, `c1_salts_eq`, `c2_salts_eq`, and `c1_payload_eq`);
2. Model alignment of `g_arr` (lane 27) and `d_arr` (lane 28) with `columnsAt23`;
3. Model alignment of `noised_c1'` (lanes 0..15) and `mask_only_c1` (lanes 16..25) with `columnsAt23`;
4. `Stage7To8Values` fields 1–5 (`reserved`). -/
theorem stage5_entry_relation_of_payment_exact {E : Type} [Field E]
    (st : StateOnlyMaskNonceStore Store)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (platform : I1.PlatformWord64)
    (contents_exact : PTOP.R2L.StdTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (hrange : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (sortTotal : GlueSortUnstableU16Total)
    (sortPerm : GlueSortUnstableU16Perm)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupMem : GlueVecDedupU16Mem)
    (intoIter : StdVecIntoIterU16)
    (zRow : ZeroizingArray32Row)
    (hrev : StdU32ReverseBitsRow)
    (htry_arr : StdTryFromSliceArrayRow)
    (guard2 : PTOP.R2L.C.GuardLibraryRows2)
    (hAlloc57 : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (halloc : Stage4AllocSuccess)
    (returned : I3.CompileReturn32 payment compiled)
    -- Model public/layout/pre data for this payment
    (g : PTOP.SpecAttempt.Public MF E (SemanticChallenges22 MF) 10 64 22)
    (hg : g.inactive = modelInactiveCode.erase modelPivot)
    (hg_order : g.order = TracePhysP.coefficientChart)
    (hshape : TraceModelP.PublicShape modelPivot g)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (pre : Columns MF 10)
    (hpre : ∀ l : Fin 16, ∀ i : Fin 1024,
      pre ⟨l.val, by omega⟩ (TracePhysP.physEquiv i) =
        (((compiled.semantic_c1.c1[l.val]!).val[i.val]!.val : Nat) : MF))
    (index : Nat) (variant : R0P.Variant) (w : Witness)
    -- Attempt inputs and accepted streams
    (H : Hash) (attempt : StateOnlyAttemptSecrets) (store ns : Store)
    (sec : Secrets) (hroot : nonzero sec.root) (ms ds : List Nat)
    (wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize))
    (hattempt_nonce : attempt.mask_nonce = sourceState sec.nonce)
    (hsalt_seed : attempt.leaf_salt_seed = wrap32 (sourceState sec.saltSeed))
    (hderef : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (sourceState sec.root))
    (hasref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.field_mask_entropy = ok (Array.to_slice (sourceState sec.root)))
    (hsalt_asref : zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
      (Array.Insts.CoreConvertAsRefSlice U8 32#usize)
      (ProverAspis.Array.Insts.ZeroizeZeroize 32#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      attempt.leaf_salt_seed = ok (Array.to_slice (sourceState sec.saltSeed)))
    (hres_rust : st.reserve store
      (sourceState (answer H (ExtraFrame.statement
        (Compile.sourcePublic (I3.publicOf32 payment compiled)).pubBytes)))
      (sourceState sec.nonce) = ok (true, ns))
    (hm :
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      (stream H false (answer H (maskFrame ctx sec.root)) 21345 initial).value = some ms)
    (hd :
      let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
      let pf := ExtraFrame.statement pub.pubBytes
      let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
      let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
      let sf := sourceFrame ctx sec.root
      let af := bindingFrame ctx
      let df := ExtraFrame.dSeed (answer H af) (answer H sf)
      (stream H true (answer H df) 4096 initial).value = some ds) :
    let pub := Compile.sourcePublic (I3.publicOf32 payment compiled)
    let pf := ExtraFrame.statement pub.pubBytes
    let bf := ExtraFrame.precommit pub.pubBytes 2 (answer H pf) sec.nonce
    let ctx : Context := ⟨answer H pf, answer H bf, sec.nonce⟩
    let hctx := timedSourceContext (sourceState ctx.digest) (sourceState ctx.nonce)
    let enc := encoderC123 modelPivot g MBase layout MWords MTower MRep pre index variant Native.domain
    let ready : Ready := finiteReady
      ⟨eraseEncoder enc w ⟨ms⟩ ds,
       (fun i => answer H (saltFrame H ctx sec.saltSeed 0x71 i)),
       (fun i => answer H (saltFrame H ctx sec.saltSeed 0xf1 i)), ms, ds⟩
    let pad : Semantic.Padding :=
      padding23 modelPivot g MBase layout MWords MTower MRep (restrictReady21 ready)
    ∃ w14 : Stage1To4SuccessWitness st payment compiled H attempt sec.nonce store,
      w14.store1 = ns ∧
      Stage5EntryRelation payment compiled w14.noised_c1' w14.val1.mask_only_c1
        w14.d_arr w14.g_arr w14.h1_pad_arr w14.c1_salts w14.c2_salts
        w14.domain w14.messages0 ready pad ∧
      -- g_arr (lane 27) and d_arr (lane 28) model alignment for Stages 5–7
      (∀ lambda chi (i : Fin 1024),
        MRep (qm31ToQ4 w14.g_arr.val[i.val]!) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            (restrictReady21 ready) lambda chi 27 (TracePhysP.physEquiv i)) ∧
      (∀ lambda chi (i : Fin 1024),
        MRep (qm31ToQ4 w14.d_arr.val[i.val]!) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            (restrictReady21 ready) lambda chi 28 (TracePhysP.physEquiv i)) ∧
      -- C1 base columns (lanes 0..25) model alignment
      (∀ lambda chi (l : Fin 16) (i : Fin 1024),
        (((w14.noised_c1'.c1[l.val]!).val[i.val]!.val : Nat) : MF) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            (restrictReady21 ready) lambda chi ⟨l.val, by omega⟩ (TracePhysP.physEquiv i)) ∧
      (∀ lambda chi (c : Fin 10) (i : Fin 1024),
        (((w14.val1.mask_only_c1[c.val]!).val[i.val]!.val : Nat) : MF) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            (restrictReady21 ready) lambda chi ⟨16 + c.val, by omega⟩ (TracePhysP.physEquiv i)) ∧
      -- Stage7To8Values fields 1–5
      w14.reserved.precommit_binding = sourceState ctx.binding ∧
      w14.reserved.mask_nonce = sourceState ctx.nonce ∧
      w14.reserved.reserved_context = hctx ∧
      w14.reserved.leaf_salt_seed = wrap32 (sourceState sec.saltSeed) := by
  intro pub pf bf ctx hctx enc ready pad
  have hms_len : ms.length = 21345 := stream_value_length H false _ 21345 initial ms hm
  have hms_lt : ∀ x ∈ ms, x < pM31 := stream_value_lt H false _ 21345 initial ms hm
  have hds_len : ds.length = 4096 := stream_value_length H true _ 4096 initial ds hd
  have hds_lt : ∀ x ∈ ds, x < pM31 := stream_value_lt H true _ 4096 initial ds hd
  -- Obtain Stage 1–4 emitted witness and its properties
  obtain ⟨w14, hst1, hnc_len, hnc_can, hnc_pos, hmo_len, hmo_can, hd_can, hg_can, hh1_can,
      hh1_actz, hh1_inact_sum, hc1_len, hc1_eq, hc2_len, hc2_eq, hdom_ok, hmsg_len, hmsg_zero,
      hbind_eq, hnonce_eq, hctx_eq, _, hsalt_eq⟩ :=
    stage14_success_to_stage5_clean st payment compiled platform guard2.toTryReserveContents reserve72
      hrange sortTotal sortPerm dedupTotal dedupMem intoIter zRow
      halloc returned H attempt store ns sec hroot ms ds wrap32 hattempt_nonce hsalt_seed
      hderef hasref hsalt_asref hres_rust hm hd
  -- Step A: Recover MaskMaterialVals for w14.material via determinism of eval H
  obtain ⟨srcSeed, hsrc_new, _, hsrc_asref⟩ := zRow.new_ok (sourceState (answer H (sourceFrame ctx sec.root)))
  obtain ⟨z0, hzeroize⟩ := zRow.zeroize_ok attempt.field_mask_entropy
  obtain ⟨cellsV, active, mat, hcellsV, hactiveV, hmb, _, hvals_mat, h2_vals⟩ :=
    stage2_mask_success_21345_vals platform guard2.toTryReserveContents reserve72 hrange
      sortTotal sortPerm dedupTotal dedupMem st H ctx sec.root hroot ms hm
      attempt store ns hattempt_nonce hderef hasref srcSeed hsrc_new z0 hzeroize hres_rust
  have hmat_res_eq : w14.reserved =
      { mask_nonce := attempt.mask_nonce
        precommit_binding := sourceState ctx.binding
        reserved_context := hctx
        leaf_salt_seed := attempt.leaf_salt_seed
        source_mask_seed := srcSeed } ∧
      w14.material = mat := by
    have hw2 := (w14.hreserve (fun out => .done (ok out))).2
    change (eval H (reserveAndBuildMaterialProgram st H attempt (sourceState ctx.binding)
      hctx store (fun out => .done (ok out)))).2 = ok (.Ok (w14.reserved, w14.material), w14.store1) at hw2
    rw [h2_vals] at hw2
    have h1 := Result.ok_injective hw2
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h1
    exact ⟨h1.1.1.symm, h1.1.2.symm⟩
  -- Step B: Recover noised_c1', val1.mask_only_c1, val1.g, val1.h1_padding values
  have hclone_eq : w14.noised_c1 = compiled.semantic_c1 := by
    have hc := state_only_trace_foundation_clone_eq compiled.semantic_c1
    exact Result.ok_injective (w14.hclone.symm.trans hc)
  have happ_eq : apply_pool_v1_pair_forest_mask_material_v1 compiled.semantic_c1 mat =
      ok (.Ok w14.val1, w14.noised_c1') := by
    rw [← hclone_eq, ← hmat_res_eq.2]; exact w14.happly
  obtain ⟨hunmasked, hmasked⟩ := apply_pool_v1_mask_material_vals platform guard2.toTryReserveContents reserve72
    hrange payment compiled returned cellsV active mat hmb.shape
    w14.val1 w14.noised_c1' happ_eq
  obtain ⟨app0, noi0, happ0, _, _, hc1_bal_each, hmo_eq0, hg_eq0, hh1_eq0⟩ :=
    apply_pool_v1_mask_material_total platform guard2.toTryReserveContents reserve72 hrange
      payment compiled returned cellsV active mat hmb.shape
  have happ_det : w14.val1 = app0 ∧ w14.noised_c1' = noi0 := by
    have h1 := Result.ok_injective (happ_eq.symm.trans happ0)
    simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at h1
    exact h1
  have hmo_eq : w14.val1.mask_only_c1 = mat.mask_only_c1 := by rw [happ_det.1]; exact hmo_eq0
  have hg_eq : w14.val1.g = mat.g := by rw [happ_det.1]; exact hg_eq0
  have hh1_eq : w14.val1.h1_padding = mat.h1_padding := by rw [happ_det.1]; exact hh1_eq0
  have h1024 : (1024#usize).val = 1024 := rfl
  let dummyCheck : prover.AttemptCheck Unit := ⟨fun _ _ => ok (true, ())⟩
  have hg_arr_val : w14.g_arr.val = mat.g.val := by
    have hlen_g : w14.val1.g.val.length = (1024#usize).val := by rw [hg_eq, hmb.shape.hg_len, h1024]
    have hfn := from_fn_closure3_eq st w14.val1.g hlen_g dummyCheck
    have heq := Result.ok_injective ((w14.hg_fn dummyCheck).symm.trans hfn)
    rw [heq]; simp [Array.from_val, hg_eq]
  have hh1_arr_val : w14.h1_pad_arr.val = mat.h1_padding.val := by
    have hlen_h1 : w14.val1.h1_padding.val.length = (1024#usize).val := by rw [hh1_eq, hmb.shape.hh1_len, h1024]
    have hfn := from_fn_closure4_eq st w14.val1.h1_padding hlen_h1 dummyCheck
    have heq := Result.ok_injective ((w14.hh1_fn dummyCheck).symm.trans hfn)
    rw [heq]; simp [Array.from_val, hh1_eq]
  -- Step C: Recover d_arr values for r ≠ 0 via zeroFactorDProgram_4096_vals
  have hmasks : pool_v1_pair_forest_copy_active_row_masks_v1 =
      ok (.Ok aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS) :=
    dynamic_active_masks_match_pinned platform guard2.toTryReserveContents reserve72 sortTotal sortPerm dedupTotal dedupMem intoIter
  have hactive_masks_eq : w14.active_masks = aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS := by
    have h1 := Result.ok_injective (w14.hmasks.symm.trans hmasks); injection h1
  have hval_ctx : ReservedStateOnlyAttemptSecrets.validate_pool_v1_context w14.reserved hctx = ok (.Ok ()) :=
    validate_pool_v1_context_timed w14.reserved (answer H pf) sec.nonce hctx_eq (hnonce_eq.trans rfl)
  let af := bindingFrame ctx
  let df := ExtraFrame.dSeed (answer H af) (answer H (sourceFrame ctx sec.root))
  obtain ⟨dseedZ, hdseed_new, hdseed_deref, _⟩ := zRow.new_ok (sourceState (answer H df))
  let exp0 : Profile21SourceExpander Hash :=
    { hash := H, seed := dseedZ, counter := 0#u64,
      block := Array.repeat 32#usize 0#u8, word := 8#usize }
  have hexp_new : Profile21SourceExpander.new oracleDigest H (sourceState (answer H df)) = ok exp0 := by
    unfold Profile21SourceExpander.new; rw [hdseed_new]; simp only [bind_ok]; rfl
  obtain ⟨sampled, hsampled_len, hsampled_can, hsampled_vals, h3_inner⟩ :=
    zeroFactorDProgram_4096_vals platform H ctx sec.root w14.reserved
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hval_ctx hbind_eq
      (by rw [hmat_res_eq.1]; exact hsrc_asref) exp0 hexp_new hdseed_deref ds hd
  have hbal_d : balanceZeroFactorD aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS sampled = ok (.Ok w14.d_vec) := by
    have hw3 := (w14.hd_prog (fun out => .done (ok out))).2
    change (eval H (zeroFactorDWithDigestProgram H w14.reserved hctx (fun out => .done (ok out)))).2 =
      ok (.Ok w14.d_vec) at hw3
    unfold zeroFactorDWithDigestProgram at hw3
    rw [hmasks, result_program_ok] at hw3
    simp only [core.result.Result.map_err, result_program_ok] at hw3
    rw [h3_inner] at hw3
    exact hw3
  have hd_arr_val : w14.d_arr.val = w14.d_vec.val := by
    have hlen_d : w14.d_vec.val.length = (1024#usize).val := by
      have := congrArg UScalar.val w14.hd_len
      simpa [alloc.vec.Vec.len_val] using this
    have hfn := from_fn_closure2_eq st w14.d_vec hlen_d dummyCheck
    have heq := Result.ok_injective ((w14.hd_fn dummyCheck).symm.trans hfn)
    rw [heq]; simp [Array.from_val]
  have hd_vals_nz : ∀ r : Fin 1024, r.val ≠ 0 →
      (w14.d_arr.val[r.val]!).c0.a.val = ds[4 * r.val]! ∧
      (w14.d_arr.val[r.val]!).c0.b.val = ds[4 * r.val + 1]! ∧
      (w14.d_arr.val[r.val]!).c1.a.val = ds[4 * r.val + 2]! ∧
      (w14.d_arr.val[r.val]!).c1.b.val = ds[4 * r.val + 3]! := by
    intro r hr0
    have h1 := balanceZeroFactorD_preserves_nonzero platform sampled hsampled_len w14.d_vec hbal_d r.val r.isLt hr0
    rw [hd_arr_val, h1, hsampled_vals r.val r.isLt]
    have hlt0 : ds[4 * r.val]! < pM31 := hds_lt _ (by rw [getElem!_pos ds _ (by omega)]; exact List.getElem_mem _)
    have hlt1 : ds[4 * r.val + 1]! < pM31 := hds_lt _ (by rw [getElem!_pos ds _ (by omega)]; exact List.getElem_mem _)
    have hlt2 : ds[4 * r.val + 2]! < pM31 := hds_lt _ (by rw [getElem!_pos ds _ (by omega)]; exact List.getElem_mem _)
    have hlt3 : ds[4 * r.val + 3]! < pM31 := hds_lt _ (by rw [getElem!_pos ds _ (by omega)]; exact List.getElem_mem _)
    have hm31v : ∀ v, v < pM31 → (m31Of v).val = v := fun v hv => by
      unfold m31Of pM31 at *
      change (BitVec.ofNat 32 v).toNat = v
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hm31v _ hlt0, hm31v _ hlt1, hm31v _ hlt2, hm31v _ hlt3⟩
  -- Step D: Balance equalities for inactive sums
  have hd_sum0 : prover.inactive_sum_k (Array.to_slice w14.d_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO := by
    rw [← hactive_masks_eq]; exact w14.hd_bal
  have hg_sum0 : prover.inactive_sum_k (Array.to_slice w14.g_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO := by
    rw [← hactive_masks_eq]; exact w14.hg_bal
  have hh1_sum0 : prover.inactive_sum_k (Array.to_slice w14.h1_pad_arr)
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.QM31.ZERO := by
    rw [← hactive_masks_eq]; exact w14.hh1_bal
  -- Step E: Model alignment for H1 padding, g, d, mask_only_c1, noised_c1'
  have hpad_active : ∀ i : Fin 1024, pad.active i =
      Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[i.val / 16]!).val (i.val % 16) :=
    model_pad_active_eq g hg layout hphys (restrictReady21 ready)
  have hpad_vals : ∀ i : Fin 1024, qm31ToQ4 w14.h1_pad_arr.val[i.val]! = pad.values i :=
    model_pad_values_eq platform g hg layout hphys (restrictReady21 ready) ms ds rfl rfl
      hms_len hms_lt hds_len hds_lt w14.h1_pad_arr hh1_can hh1_actz
      (fun j => by
        obtain ⟨hne0, hact_f, hcnt_j⟩ := emittedPaddingRow_props j
        have hact_r : active.val[(emittedPaddingRow j).val]! = false := by
          rw [hmb.shape.hmatch _ (emittedPaddingRow j).isLt]; exact hact_f
        have hk_eq : countInactiveFrom active 0#usize (emittedPaddingRow j).val 0 = j.val := by
          rw [countInactiveFrom_eq_range, ← List.range_eq_range', List.countP_eq_length_filter]
          have hcongr : (List.range (emittedPaddingRow j).val).filter (fun i => !active.val[i]! && decide (i ≠ (0#usize).val)) =
              (List.range (emittedPaddingRow j).val).filter (fun i => decide (i ≠ 0) && !maskBitAt i) := by
            apply List.filter_congr
            intro i hi
            have hilt : i < 1024 := lt_trans (List.mem_range.mp hi) (emittedPaddingRow j).isLt
            rw [hmb.shape.hmatch i hilt, Bool.and_comm]; rfl
          exact (congrArg List.length hcongr).trans hcnt_j
        have hv := hvals_mat.h1_pad_val (emittedPaddingRow j).val (emittedPaddingRow j).isLt hne0 hact_r
        dsimp only at hv
        rw [hk_eq] at hv
        change (w14.h1_pad_arr.val[(emittedPaddingRow j).val]!).c0.a.val = _ ∧ _
        rw [hh1_arr_val, hv]
        have hlt0 : ms[18109 + 4 * j.val]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        have hlt1 : ms[18109 + 4 * j.val + 1]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        have hlt2 : ms[18109 + 4 * j.val + 2]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        have hlt3 : ms[18109 + 4 * j.val + 3]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        exact ⟨m31Of_val_lt hlt0, m31Of_val_lt hlt1, m31Of_val_lt hlt2, m31Of_val_lt hlt3⟩)
      hh1_sum0
  have hg_model : ∀ lambda chi (i : Fin 1024),
      MRep (qm31ToQ4 w14.g_arr.val[i.val]!) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          (restrictReady21 ready) lambda chi 27 (TracePhysP.physEquiv i) := fun lambda chi =>
    model_g_col_eq platform g hg layout hphys pre index variant (restrictReady21 ready) ms ds
      rfl rfl hms_len hms_lt hds_len hds_lt w14.g_arr hg_can
      (fun r hr0 => by
        rw [hg_arr_val, hvals_mat.g_val r.val r.isLt hr0]
        have hlt0 : ms[14013 + 4 * r.val]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        have hlt1 : ms[14013 + 4 * r.val + 1]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        have hlt2 : ms[14013 + 4 * r.val + 2]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        have hlt3 : ms[14013 + 4 * r.val + 3]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        exact ⟨m31Of_val_lt hlt0, m31Of_val_lt hlt1, m31Of_val_lt hlt2, m31Of_val_lt hlt3⟩)
      hg_sum0 lambda chi
  have hd_model_all : ∀ (r21 : Ready21), r21.maskWords = ms → r21.dWords = ds →
      ∀ lambda chi (i : Fin 1024),
        MRep (qm31ToQ4 w14.d_arr.val[i.val]!) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            r21 lambda chi 28 (TracePhysP.physEquiv i) := fun r21 hmr hdr lambda chi =>
    model_d_col_eq platform g hg layout hphys pre index variant r21 ms ds
      hmr hdr hms_len hms_lt hds_len hds_lt w14.d_arr hd_can hd_vals_nz hd_sum0 lambda chi
  have hmo_model_all : ∀ (r21 : Ready21), r21.maskWords = ms → r21.dWords = ds →
      ∀ lambda chi (c : Fin 10) (i : Fin 1024),
        (((w14.val1.mask_only_c1[c.val]!).val[i.val]!.val : Nat) : MF) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            r21 lambda chi ⟨16 + c.val, by omega⟩ (TracePhysP.physEquiv i) := fun r21 hmr hdr lambda chi =>
    model_mask_only_col_eq platform g hg layout hphys pre index variant r21 ms ds
      hmr hdr hms_len hms_lt hds_len hds_lt w14.val1.mask_only_c1 hmo_len hmo_can
      (fun c r hr0 => by
        rw [hmo_eq, Array.getElem!_Nat_eq, hvals_mat.mask_only_val c.val c.isLt r.val r.isLt hr0]
        have hlt : ms[3773 + 1024 * c.val + r.val]! < pM31 :=
          hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        exact m31Of_val_lt hlt)
      (fun c hc => by rw [hmo_eq, Array.getElem!_Nat_eq]; exact hmb.mo_bal c hc)
      lambda chi
  have hnc_model_all : ∀ (r21 : Ready21), r21.maskWords = ms → r21.dWords = ds →
      ∀ lambda chi (l : Fin 16) (i : Fin 1024),
        (((w14.noised_c1'.c1[l.val]!).val[i.val]!.val : Nat) : MF) =
          columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            r21 lambda chi ⟨l.val, by omega⟩ (TracePhysP.physEquiv i) := fun r21 hmr hdr lambda chi =>
    model_noised_c1_col_eq platform g hg layout hphys hshape compiled pre hpre index variant
      r21 ms ds hmr hdr hms_len hms_lt hds_len hds_lt w14.noised_c1' hnc_len hnc_can
      hunmasked
      (fun j hj => by
        have h1 := hmasked j hj
        rw [hvals_mat.c1_val j.val j.isLt] at h1
        have hlt : ms[j.val]! < pM31 := hms_lt _ (by rw [getElem!_pos ms _ (by omega)]; exact List.getElem_mem _)
        unfold PVQM31.absM31 at h1 ⊢
        rw [m31Of_val_lt hlt] at h1
        exact h1)
      (fun l hl => by rw [happ_det.2]; exact hc1_bal_each l hl)
      lambda chi
  -- Step F: DomainValuesOk, real Stage 5 C1 encoder existence, & unconditional `emittedC1FibreBytes`
  have hdom_vals : DomainValuesOk w14.domain :=
    domain_new_values_ok platform hrev contents_exact w14.domain w14.hdom
  have hc1_pay_cond :
      ∀ (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
        (first : Array host_semantic.Column 27#usize)
        (s1 : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
        (lanes : alloc.vec.Vec Usize)
        (words : alloc.vec.Vec host_commitment.Word)
        (msgOut : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)),
        core.array.from_fn 26#usize
          (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
            oracleDigest (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest))
          (w14.noised_c1', w14.val1.mask_only_c1) = ok c1 →
        host_semantic.first_columns c1 w14.d_arr = ok first →
        prover.write_c1_columns (alloc.vec.Vec.deref_mut w14.messages0).1 first = ok s1 →
        host_commitment.commitment_lanes .C1 = ok (.Ok lanes) →
        host_commitment.encode_lanes w14.domain
          (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut w14.messages0).2 s1)) .S2
          (alloc.vec.Vec.deref lanes) (alloc.vec.Vec.new host_commitment.Word)
          (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize)) =
          ok (.Ok (), words, msgOut) →
        ∀ u, u < 2 ^ 18 →
          PTOP.R2L.Facts.fibreModelBytes (alloc.vec.Vec.deref words) (alloc.vec.Vec.deref lanes) u =
            ready.payload u := by
    intro c1 first s1 lanes words msgOut hc1 hfirst hwrite hlanes henc u hu
    let r21_enc : Ready21 := ⟨fun _ => [], ms, ds⟩
    have hpay := c1_payload_eq_of_model_cols oracleDigest
      (prover.Backend.Insts.Aspis_r1_cost_probeHost_semanticCommitments oracleDigest)
      platform contents_exact htry_arr g hg_order layout pre index variant r21_enc
      w14.domain hdom_vals w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.messages0
      hmsg_len
      (fun l hl => by simpa [Array.getElem!_Nat_eq] using hnc_len l hl)
      (fun l hl r hr => by simpa [Array.getElem!_Nat_eq] using hnc_can l hl r hr)
      (fun l r => by
        rw [← natCast_m31_eq_embed_absM31]
        have h1 := hnc_model_all r21_enc rfl rfl 0 0 l r
        rw [Array.getElem!_Nat_eq] at h1
        exact h1)
      (fun c hc => by simpa [Array.getElem!_Nat_eq] using hmo_len c hc)
      (fun c hc r hr => by simpa [Array.getElem!_Nat_eq] using hmo_can c hc r hr)
      (fun c r => by
        rw [← natCast_m31_eq_embed_absM31]
        have h1 := hmo_model_all r21_enc rfl rfl 0 0 c r
        rw [Array.getElem!_Nat_eq] at h1
        exact h1)
      (fun r hr => ⟨⟨(hd_can r hr).1, (hd_can r hr).2.1⟩, ⟨(hd_can r hr).2.2.1, (hd_can r hr).2.2.2⟩⟩)
      (fun r => by
        rw [← mrep_qm31ToQ4_eq_absQM31 _ (hd_can r.val r.isLt)]
        exact hd_model_all r21_enc rfl rfl 0 0 r)
      c1 first s1 lanes words msgOut hc1 hfirst hwrite hlanes henc u hu
    exact hpay
  have hc1_pay : ∀ u, u < 2 ^ 18 →
      emittedC1FibreBytes w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr w14.domain w14.messages0 u =
        ready.payload u := by
    obtain ⟨c1, hc1_from⟩ :=
      build_with_material_from_fn_total platform w14.noised_c1' w14.val1.mask_only_c1
    have h015 := I3.c1_from_fn_lanes23 oracleDigest realBackendCommitments
      w14.noised_c1' w14.val1.mask_only_c1 c1 hc1_from
    have h1625 := c1_from_fn_mask_only oracleDigest realBackendCommitments
      w14.noised_c1' w14.val1.mask_only_c1 c1 hc1_from
    have hc1_len' : ∀ i, i < 26 → (c1.val[i]!).val.length = 1024 := by
      intro i hi
      rw [← Array.getElem!_Nat_eq]
      by_cases hlt : i < 16
      · rw [h015 i hlt]; exact hnc_len i hlt
      · have hj : i - 16 < 10 := by omega
        have hi_eq : 16 + (i - 16) = i := by omega
        have hm := h1625 (i - 16) hj
        rw [hi_eq] at hm
        rw [hm]; exact hmo_len (i - 16) hj
    have hc1_canon' : ∀ i, i < 26 → ∀ r, r < 1024 → ((c1.val[i]!).val[r]!).val < 2147483647 := by
      intro i hi r hr
      have hlen_i : (c1.val[i]!).val.length = 1024 := hc1_len' i hi
      have h1 : PVQM31.CanonM31 (c1[i]!).val[r]! := by
        by_cases hlt : i < 16
        · rw [h015 i hlt]; exact hnc_can i hlt r hr
        · have hj : i - 16 < 10 := by omega
          have hi_eq : 16 + (i - 16) = i := by omega
          have hm := h1625 (i - 16) hj
          rw [hi_eq] at hm
          rw [hm]; exact hmo_can (i - 16) hj r hr
      simpa [Array.getElem!_Nat_eq, PVQM31.CanonM31, AspisV8R15.ExactTowerBase.P] using h1
    obtain ⟨first, hfirst_ok, hfirst_base, hfirst_ext⟩ :=
      PTOP.R2L.S57.first_columns_eq platform c1 w14.d_arr hc1_len'
    let dm0 := alloc.vec.Vec.deref_mut w14.messages0
    have hdm0_len : dm0.1.val.length = 29 := by
      simp only [dm0, alloc.vec.Vec.deref_mut]; exact hmsg_len
    obtain ⟨s1, hs1_ok, hs1_len, hs1_base, _, _, hs1_28⟩ :=
      write_c1_columns_total platform dm0.1 hdm0_len first w14.d_arr
        (fun i hi => by
          obtain ⟨a, ha_eq, ha_val⟩ := hfirst_base i hi
          refine ⟨a, ha_eq, fun r hr => ?_⟩
          have ha_len : a.val.length = 1024 := by
            have h1024 : (1024#usize).val = 1024 := rfl
            simpa [h1024] using a.property
          have hlt_a : r < a.val.length := by omega
          have hlt_c : r < (c1.val[i]!).val.length := by rw [hc1_len' i hi]; exact hr
          rw [getElem!_eq_getElem_any_g5 a.val hlt_a]
          have h1 := hc1_canon' i hi r hr
          rw [getElem!_eq_getElem_any_g5 (c1.val[i]!).val hlt_c] at h1
          have ha_el : a.val[r]'hlt_a = (c1.val[i]!).val[r]'hlt_c := by simp [ha_val]
          rw [ha_el]; exact h1)
        hfirst_ext
        (fun r hr => by
          have hd_len : w14.d_arr.val.length = 1024 := by
            have h1024 : (1024#usize).val = 1024 := rfl
            simpa [h1024] using w14.d_arr.property
          have hlt_d : r < w14.d_arr.val.length := by omega
          rw [getElem!_eq_getElem_any_g5 w14.d_arr.val hlt_d]
          have h := hd_can r hr
          rw [getElem!_eq_getElem_any_g5 w14.d_arr.val hlt_d] at h
          rcases h with ⟨h1, h2, h3, h4⟩
          exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩)
    let v1 := dm0.2 s1
    have hv1_val : v1.val = s1.val := rfl
    have hdv1 : (alloc.vec.Vec.deref v1).val = s1.val := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hv1_val]
    have hv1_len : (alloc.vec.Vec.deref v1).val.length = 29 := by
      rw [hdv1]; exact hs1_len
    obtain ⟨lanes1, hlanes1_ok, hlanes1_val⟩ := commitment_lanes_c1_ok_exact guard2 hAlloc57
    have hlanes1_dlen : (alloc.vec.Vec.deref lanes1).val.length = 27 := by
      simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]; rfl
    have hlanes1_lt : ∀ j, j < (alloc.vec.Vec.deref lanes1).val.length →
        (alloc.vec.Vec.deref lanes1).val[j]!.val < 29 := by
      intro j hj
      have hv : (alloc.vec.Vec.deref lanes1).val = c1Lanes := by
        simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]
      rw [hv] at hj ⊢
      simp only [c1Lanes, List.length_cons, List.length_nil] at hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
      | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 =>
        rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits]
      | n + 27 => omega
    have hclean1 : ∀ j, j < (alloc.vec.Vec.deref lanes1).val.length →
        let l := ((alloc.vec.Vec.deref lanes1).val[j]!).val
        let arr := (alloc.vec.Vec.deref v1).val[l]!
        (l < 26 → ∀ r, r < 1024 → BaseWideClean arr.val[r]!) ∧
        (26 ≤ l → ∀ r, r < 1024 → ExtWideClean arr.val[r]!) := by
      intro j hj
      have hv : (alloc.vec.Vec.deref lanes1).val = c1Lanes := by
        simp only [alloc.vec.Vec.deref, Slice.from_val, hlanes1_val]
      dsimp only
      rw [hv, hdv1]
      constructor
      · intro hl26 r hr
        have hlt26 : (c1Lanes[j]!).val < 26 := hl26
        obtain ⟨a, ha_eq, _⟩ := hfirst_base (c1Lanes[j]!).val hlt26
        rw [hs1_base (c1Lanes[j]!).val hlt26 a ha_eq, wideLaneOfM31_getElem! a hr]
        simp [BaseWideClean, wideExactOfM31, aspis_core.field.QM31.ZERO,
          aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
      · intro hge26 r hr
        have hl28 : (c1Lanes[j]!).val = 28 := by
          rw [hlanes1_dlen] at hj
          match j with
          | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
          | 19 | 20 | 21 | 22 | 23 | 24 | 25 =>
            exfalso; rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits] at hge26
          | 26 => rcases PlatformWord.numBits_eq with hbits | hbits <;> simp [c1Lanes, UScalar.val, hbits]
          | n + 27 => omega
        rw [hl28, hs1_28, wideLaneOfQM31_getElem! w14.d_arr hr]
        simp [ExtWideClean, wideExactOfQM31, aspis_core.field.QM31.ZERO,
          aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
    obtain ⟨words1, saved1, henc1_ok, _, _, _⟩ :=
      encode_lanes_total_exact guard2 hAlloc57 w14.domain hdom_ok hdom_vals.xy_len
        (alloc.vec.Vec.deref v1) hv1_len (alloc.vec.Vec.deref lanes1) (by omega) hlanes1_lt hclean1
        (alloc.vec.Vec.new host_commitment.Word) rfl (alloc.vec.Vec.new WideLane) rfl
    intro u hu
    have hres : emittedC1FibreResult w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr
        w14.domain w14.messages0 u =
        ok (PTOP.R2L.Facts.fibreModelBytes (alloc.vec.Vec.deref words1)
          (alloc.vec.Vec.deref lanes1) u) := by
      unfold emittedC1FibreResult
      rw [hc1_from]
      simp only [bind_tc_eq, bind_ok]
      rw [hfirst_ok]
      simp only [bind_tc_eq, bind_ok]
      change (do
        let s1' ← prover.write_c1_columns dm0.1 first
        let rlanes ← host_commitment.commitment_lanes .C1
        match rlanes with
        | .Err _ => fail .panic
        | .Ok lanes =>
          let r ← host_commitment.encode_lanes w14.domain
            (alloc.vec.Vec.deref (dm0.2 s1')) .S2
            (alloc.vec.Vec.deref lanes) (alloc.vec.Vec.new host_commitment.Word)
            (alloc.vec.Vec.new WideLane)
          match r.1 with
          | .Err _ => fail .panic
          | .Ok () => ok (PTOP.R2L.Facts.fibreModelBytes (alloc.vec.Vec.deref r.2.1) (alloc.vec.Vec.deref lanes) u)) = _
      rw [hs1_ok]
      simp only [bind_tc_eq, bind_ok]
      rw [hlanes1_ok]
      simp only [bind_tc_eq, bind_ok]
      rw [henc1_ok]
      simp only [bind_tc_eq, bind_ok]
    have hex : ∃ bs, emittedC1FibreResult w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr
        w14.domain w14.messages0 u = ok bs := ⟨_, hres⟩
    have hval : emittedC1FibreBytes w14.noised_c1' w14.val1.mask_only_c1 w14.d_arr
        w14.domain w14.messages0 u =
        PTOP.R2L.Facts.fibreModelBytes (alloc.vec.Vec.deref words1)
          (alloc.vec.Vec.deref lanes1) u := by
      unfold emittedC1FibreBytes
      dsimp only
      simp only [hex, ↓reduceDIte]
      have hch := hres.symm.trans (Classical.choose_spec hex)
      exact (Result.ok.injEq.mp hch).symm
    rw [hval]
    exact hc1_pay_cond c1 first s1 lanes1 words1 saved1
      hc1_from hfirst_ok hs1_ok hlanes1_ok henc1_ok u hu
  -- Step G: Assemble Stage5EntryRelation with ZERO hypothesis on ready or pad
  refine ⟨w14, hst1, ?_, hg_model, hd_model_all (restrictReady21 ready) rfl rfl,
    hnc_model_all (restrictReady21 ready) rfl rfl,
    hmo_model_all (restrictReady21 ready) rfl rfl,
    hbind_eq, hnonce_eq, hctx_eq, hsalt_eq⟩
  exact stage5_entry_relation_of_stage14 w14 ready pad
    hnc_len hnc_can hnc_pos hmo_len hmo_can hd_can hg_can hh1_can hh1_actz hh1_inact_sum
    hc1_len hc1_eq hc2_len hc2_eq hdom_ok hmsg_len hmsg_zero
    (fun u hu => finiteSalts_lookup _ (2 ^ 18) u hu)
    (fun u hu => finiteSalts_lookup _ (2 ^ 18) u hu)
    hpad_active hpad_vals hc1_pay


end GlueStage5EntryExact

section CallbacksA1Exact
open PVQM31

private theorem slice_idx_mut_ok_cb {T : Type} (s : Slice T) (i : Usize)
    (hi : i.val < s.val.length) :
    ∃ p : T × (T → Slice T), Slice.index_mut_usize s i = ok p ∧
      p.1 = s.val[i.val]'hi ∧ ∀ x, (p.2 x).val = s.val.set i.val x := by
  have hi' : i.val < s.length := hi
  obtain ⟨p, hp, h1, h2⟩ := I2.spec_to_ok29 (Slice.index_mut_usize_spec s i hi')
  exact ⟨p, hp, h1, fun x => by rw [h2]; simp [Slice.set, Slice.setAtNat]⟩

private theorem vec_idx_mut_ok_cb {T : Type} (v : alloc.vec.Vec T) (i : Usize) (hi : i.val < v.val.length) :
    ∃ (elem : T) (back : T → alloc.vec.Vec T),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i = ok (elem, back) ∧
      elem = v.val[i.val]'hi ∧
      ∀ x, (back x).val = v.val.set i.val x := by
  obtain ⟨⟨elem, sback⟩, h, hv, hback⟩ := slice_idx_mut_ok_cb v.slice i hi
  refine ⟨elem, fun x => ⟨sback x⟩, ?_, hv, fun x => hback x⟩
  simp only [alloc.vec.Vec.index_mut, core.slice.index.Usize.index_mut, h, bind_tc_eq, bind_ok]
  rfl

private theorem getElem!_set_self_cb {α : Type} [Inhabited α] (l : List α) (i : Nat) (x : α) (hi : i < l.length) :
    (l.set i x)[i]! = x := by
  rw [getElem!_pos _ i (by rw [List.length_set]; exact hi), List.getElem_set_self (by rw [List.length_set]; exact hi)]

private theorem getElem!_set_ne_cb {α : Type} [Inhabited α] (l : List α) (i j : Nat) (x : α) (hne : i ≠ j) :
    (l.set i x)[j]! = l[j]! := by
  by_cases hj : j < l.length
  · rw [getElem!_pos _ j (by rw [List.length_set]; exact hj), List.getElem_set_ne hne, getElem!_pos _ j hj]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_set]; omega),
        List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)]

private theorem toGlueCanonQM31 {q : aspis_core.field.QM31} (hq : PVQM31.CanonQM31 q) :
    PTOP.R2L.Glue.CanonQM31 q :=
  ⟨hq.1.1, hq.1.2, hq.2.1, hq.2.2⟩

private theorem absQM31_q4ToQM31_eq_mrep (x : Q4) :
    absQM31 (q4ToQM31 x) = MRep x := by
  rw [← mrep_qm31ToQ4_eq_absQM31 (q4ToQM31 x) (toGlueCanonQM31 (q4ToQM31_canon x)), qm31ToQ4_q4ToQM31]

private theorem mrep_add_law (a b : Q4) : MRep (Semantic.add a b) = MRep a + MRep b := by
  have ha : MRep a = FieldInstance54.limbsToQM31 a := FieldInstanceVb.rep54 a
  have hb : MRep b = FieldInstance54.limbsToQM31 b := FieldInstanceVb.rep54 b
  have hab : MRep (Semantic.add a b) = FieldInstance54.limbsToQM31 (Semantic.add a b) :=
    FieldInstanceVb.rep54 (Semantic.add a b)
  rw [ha, hb, hab]
  have hfin : ∀ x y : Fin 2147483647,
      FieldInstance54.m31Res ⟨(x.val + y.val) % 2147483647, Nat.mod_lt _ (by decide)⟩ =
      FieldInstance54.m31Res x + FieldInstance54.m31Res y := by
    intro x y
    apply ZMod.val_injective
    simp only [FieldInstance54.m31Res, ZMod.val_add]
    rfl
  ext <;> simp only [FieldInstance54.limbsToQM31, Semantic.add, hfin] <;> rfl

private theorem list_getElem!_irrel_qm31 (l : List aspis_core.field.QM31) (i : Nat) (hi : i < l.length)
    (h1 h2 : Inhabited aspis_core.field.QM31) :
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 (fun a i => i < a.length)
      List.instGetElem?NatLtLength h1 l i =
    @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31 (fun a i => i < a.length)
      List.instGetElem?NatLtLength h2 l i := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem usize_1024_val_any : (1024#usize).val = 1024 := by
  cases System.Platform.numBits_eq with
  | inl h => simp [UScalar.val, h]
  | inr h => simp [UScalar.val, h]

/-! ## 1. `s57ColumnsModel` vs `columnsAt23` (All 29 Lanes, All 1024 Physical Rows) -/


private theorem q4ListToArray1024_getElem! (hs : List Q4) (r : Nat) (hr : r < 1024) :
    (q4ListToArray1024 hs).val[r]! = q4ToQM31 (hs.getD r Semantic.zero) := by
  have hval : (q4ListToArray1024 hs).val =
      (List.range 1024).map fun i => q4ToQM31 (hs.getD i Semantic.zero) :=
    Array.from_val _ _
  rw [getElem!_pos _ r (by rw [hval, List.length_map, List.length_range]; exact hr)]
  simp only [hval, List.getElem_map, List.getElem_range]

attribute [local irreducible] q4ListToArray1024 wideLaneOfQM31

private theorem dite_choose_eq_cb {α : Type} (r : Result α) (x d : α) (hr : r = ok x) :
    (open Classical in if h : ∃ y, r = ok y then Classical.choose h else d) = x := by
  open Classical in
  have hex : ∃ y, r = ok y := ⟨x, hr⟩
  rw [dite_eq_left hex]
  exact Result.ok_injective ((Classical.choose_spec hex).symm.trans hr)

private theorem s57EncodeC2_of_steps
    (domain : host_commitment.EncodingDomain)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (g_arr : Array aspis_core.field.QM31 1024#usize) (r : Ready) (hs : List Q4) (u : Nat)
    {m26 : Array aspis_core.field.wide_exact.WideExact 1024#usize}
    {back0 : Array aspis_core.field.wide_exact.WideExact 1024#usize →
      alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {a2 : Array aspis_core.field.wide_exact.WideExact 1024#usize}
    {m27 : Array aspis_core.field.wide_exact.WideExact 1024#usize}
    {back1 : Array aspis_core.field.wide_exact.WideExact 1024#usize →
      alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {a5 : Array aspis_core.field.wide_exact.WideExact 1024#usize}
    {lanes : alloc.vec.Vec Usize}
    {res1 res2 : core.result.Result Unit alloc.collections.TryReserveError}
    {v_w : alloc.vec.Vec host_commitment.Word}
    {v_m : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    {words : alloc.vec.Vec host_commitment.Word}
    {msgOut : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize)}
    (hp0 : alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      messages0 26#usize = ok (m26, back0))
    (ha2 : prover.write_extension m26 (q4ListToArray1024 hs) = ok a2)
    (hp1 : alloc.vec.Vec.index_mut
      (core.slice.index.SliceIndexUsizeSlice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      (back0 a2) 27#usize = ok (m27, back1))
    (ha5 : prover.write_extension m27 g_arr = ok a5)
    (hlanes : host_commitment.commitment_lanes .C2 = ok (.Ok lanes))
    (hr1 : alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new host_commitment.Word) (alloc.vec.Vec.len lanes) = ok (res1, v_w))
    (hr2 : alloc.vec.Vec.try_reserve_exact alloc.alloc.Global
      (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize))
      (alloc.vec.Vec.len lanes) = ok (res2, v_m))
    (henc : host_commitment.encode_lanes domain (alloc.vec.Vec.deref (back1 a5)) .S2
      (alloc.vec.Vec.deref lanes) v_w v_m = ok (.Ok (), words, msgOut)) :
    s57EncodeC2 domain messages0 g_arr r hs u =
      fibreModelBytes (alloc.vec.Vec.deref words) (alloc.vec.Vec.deref lanes) u := by
  unfold s57EncodeC2
  apply dite_choose_eq_cb
  dsimp only
  rw [hp0]; simp only [bind_ok]
  rw [ha2]; simp only [bind_ok]
  rw [hp1]; simp only [bind_ok]
  rw [ha5]; simp only [bind_ok]
  rw [hlanes]; simp only [bind_ok]
  rw [hr1]; simp only [bind_ok]
  rw [hr2]; simp only [bind_ok]
  rw [henc]; simp only [bind_ok]

/-- Step 1 of `s57EncodeC2`: pure execution to `encode_lanes` output `(words, lanes)` and `fibreModelBytes`. -/
private theorem s57EncodeC2_exec_step_exact
    (guard2 : GuardLibraryRows2)
    (hAlloc : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (ready : Ready)
    (domain : host_commitment.EncodingDomain) (hdom_lv : DomainLevelsOk domain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec WideLane)
    (hmsg_len : messages0.val.length = 29)
    (g_arr : Array aspis_core.field.QM31 1024#usize)
    (hg_can : ∀ r < 1024, PVQM31.CanonQM31 g_arr.val[r]!)
    (hs : List Q4) (u : Nat) :
    ∃ (v1 : alloc.vec.Vec WideLane)
      (lanes : alloc.vec.Vec Usize)
      (words : alloc.vec.Vec host_commitment.Word)
      (msgOut : alloc.vec.Vec WideLane),
      v1.val.length = 29 ∧
      v1.val[26]! = wideLaneOfQM31 (q4ListToArray1024 hs) ∧
      v1.val[27]! = wideLaneOfQM31 g_arr ∧
      lanes.val = [26#usize, 27#usize] ∧
      host_commitment.encode_lanes domain (alloc.vec.Vec.deref v1) .S2 (alloc.vec.Vec.deref lanes)
        (alloc.vec.Vec.new host_commitment.Word)
        (alloc.vec.Vec.new WideLane) =
        ok (.Ok (), words, msgOut) ∧
      s57EncodeC2 domain messages0 g_arr (restrictReady ready) hs u =
        fibreModelBytes (alloc.vec.Vec.deref words) (alloc.vec.Vec.deref lanes) u := by
  have platform : I1.PlatformWord64 := guard2.platform
  have h26v : (26#usize).val = 26 := rfl
  have h27v : (27#usize).val = 27 := rfl
  let h1 := q4ListToArray1024 hs
  have hh1_at : ∀ r < 1024, h1.val[r]! = q4ToQM31 (hs.getD r Semantic.zero) :=
    q4ListToArray1024_getElem! hs
  have hh1_can : ∀ r < 1024, PVQM31.CanonQM31 h1.val[r]! := fun r hr => by
    rw [hh1_at r hr]; exact q4ToQM31_canon _
  obtain ⟨m26, back0, hp0, _, hp0_back⟩ :=
    vec_idx_mut_ok_cb messages0 26#usize (by rw [hmsg_len, h26v]; omega)
  let a2 := wideLaneOfQM31 h1
  have ha2_ok : prover.write_extension m26 h1 = ok a2 :=
    write_extension_eq platform m26 h1 (fun r hr => by
      rw [list_getElem!_irrel_qm31 h1.val r (by rw [h1.property, usize_1024_val_any]; exact hr) _ inferInstance]
      exact hh1_can r hr)
  have ha2_vals : ∀ r < 1024, a2.val[r]! = wideExactOfQM31 h1.val[r]! := fun r hr => by
    have h := wideLaneOfQM31_getElem! h1 hr
    rw [list_getElem!_irrel_qm31 h1.val r (by rw [h1.property, usize_1024_val_any]; exact hr) _ inferInstance] at h
    exact h
  have hv0_len : (back0 a2).val.length = 29 := by rw [hp0_back, List.length_set, hmsg_len]
  obtain ⟨m27, back1, hp1, _, hp1_back⟩ :=
    vec_idx_mut_ok_cb (back0 a2) 27#usize (by rw [hv0_len, h27v]; omega)
  let a5 := wideLaneOfQM31 g_arr
  have ha5_ok : prover.write_extension m27 g_arr = ok a5 :=
    write_extension_eq platform m27 g_arr (fun r hr => by
      rw [list_getElem!_irrel_qm31 g_arr.val r (by rw [g_arr.property, usize_1024_val_any]; exact hr) _ inferInstance]
      exact hg_can r hr)
  have ha5_vals : ∀ r < 1024, a5.val[r]! = wideExactOfQM31 g_arr.val[r]! := fun r hr => by
    have h := wideLaneOfQM31_getElem! g_arr hr
    rw [list_getElem!_irrel_qm31 g_arr.val r (by rw [g_arr.property, usize_1024_val_any]; exact hr) _ inferInstance] at h
    exact h
  let v1 := back1 a5
  have hv1_len : v1.val.length = 29 := by rw [hp1_back, List.length_set, hv0_len]
  have hv1_26 : v1.val[26]! = a2 := by
    change (back1 a5).val[26]! = a2
    rw [hp1_back, h27v, getElem!_set_ne_cb _ _ _ _ (by omega), hp0_back, h26v,
        getElem!_set_self_cb _ _ _ (by rw [hmsg_len]; omega)]
  have hv1_27 : v1.val[27]! = a5 := by
    change (back1 a5).val[27]! = a5
    rw [hp1_back, h27v, getElem!_set_self_cb _ _ _ (by rw [hv0_len]; omega)]
  obtain ⟨lanes, hlanes_ok, hlanes_val⟩ := commitment_lanes_c2_ok_exact guard2 hAlloc
  have hlanes_val' : lanes.val = [26#usize, 27#usize] := hlanes_val
  have hlanes_len : lanes.val.length = 2 := by rw [hlanes_val']; rfl
  have hlen_lanes : alloc.vec.Vec.len lanes = 2#usize := by
    apply UScalar.eq_of_val_eq; change lanes.val.length = (2#usize).val
    rw [hlanes_len]; rfl
  obtain ⟨v_w, hr1_ok, hr1_val⟩ := try_reserve_exact_of_s57_exact (T := host_commitment.Word) guard2 hAlloc
    (alloc.vec.Vec.len lanes) (by rw [hlen_lanes]; exact ⟨rfl, Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inl rfl⟩)⟩)
  obtain ⟨v_m, hr2_ok, hr2_val⟩ := try_reserve_exact_of_s57_exact (T := WideLane) guard2 hAlloc
    (alloc.vec.Vec.len lanes) (by rw [hlen_lanes]; exact ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, HEq.rfl, Or.inl rfl⟩))⟩)
  have hvw_eq : v_w = alloc.vec.Vec.new host_commitment.Word := by
    apply alloc.vec.Vec.ext; rw [hr1_val]; rfl
  have hvm_eq : v_m = alloc.vec.Vec.new WideLane := by
    apply alloc.vec.Vec.ext; rw [hr2_val]; rfl
  have ha2_ext : ∀ r < 1024, ExtWideClean a2.val[r]! := by
    intro r hr; rw [ha2_vals r hr]
    simp [ExtWideClean, wideExactOfQM31, aspis_core.field.QM31.ZERO,
      aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
  have ha5_ext : ∀ r < 1024, ExtWideClean a5.val[r]! := by
    intro r hr; rw [ha5_vals r hr]
    simp [ExtWideClean, wideExactOfQM31, aspis_core.field.QM31.ZERO,
      aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]
  have hdl_val : (alloc.vec.Vec.deref lanes).val = [26#usize, 27#usize] := by
    simpa [alloc.vec.Vec.deref] using hlanes_val'
  obtain ⟨words, msgOut, henc_ok, _⟩ := encode_lanes_total_exact guard2 hAlloc domain hdom_lv hdom_xy
    (alloc.vec.Vec.deref v1) (by simpa [alloc.vec.Vec.deref] using hv1_len)
    (alloc.vec.Vec.deref lanes) (by rw [hdl_val]; simp)
    (fun j hj => by
      have : j < 2 := by simpa [hdl_val] using hj
      have hget : (alloc.vec.Vec.deref lanes).val[j]! = ([26#usize, 27#usize] : List Usize)[j]! := by rw [hdl_val]
      rw [hget]; interval_cases j <;> simp only [List.getElem!_cons_zero, List.getElem!_cons_succ, h26v, h27v] <;> omega)
    (fun j hj => by
      have hj2 : j < 2 := by simpa [hdl_val] using hj
      have hget : (alloc.vec.Vec.deref lanes).val[j]! = ([26#usize, 27#usize] : List Usize)[j]! := by rw [hdl_val]
      have hdv : (alloc.vec.Vec.deref v1).val = v1.val := by simp [alloc.vec.Vec.deref]
      dsimp only
      rw [hget, hdv]
      interval_cases j
      · simp only [List.getElem!_cons_zero, h26v]
        refine ⟨fun hlt => by omega, fun _ r hr => ?_⟩
        rw [getElem!_pos v1.val 26 (by omega),
            show v1.val[26]'(by omega) = a2 by rw [← getElem!_pos v1.val 26 (by omega)]; exact hv1_26]
        exact ha2_ext r hr
      · simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, h27v]
        refine ⟨fun hlt => by omega, fun _ r hr => ?_⟩
        rw [getElem!_pos v1.val 27 (by omega),
            show v1.val[27]'(by omega) = a5 by rw [← getElem!_pos v1.val 27 (by omega)]; exact hv1_27]
        exact ha5_ext r hr)
    v_w hr1_val v_m hr2_val
  have hs57_eq : s57EncodeC2 domain messages0 g_arr (restrictReady ready) hs u =
      fibreModelBytes (alloc.vec.Vec.deref words) (alloc.vec.Vec.deref lanes) u :=
    s57EncodeC2_of_steps domain messages0 g_arr (restrictReady ready) hs u
      hp0 ha2_ok hp1 ha5_ok hlanes_ok hr1_ok hr2_ok henc_ok
  rw [hvw_eq, hvm_eq] at henc_ok
  exact ⟨v1, lanes, words, msgOut, hv1_len, hv1_26, hv1_27, hlanes_val', henc_ok, hs57_eq⟩

/-- Step 2 of `s57EncodeC2`: combine `s57EncodeC2_exec_step` with `encode_lanes_c2_val`. -/
private theorem s57EncodeC2_eq_fibre_cb_exact
    (guard2 : GuardLibraryRows2)
    (contents : PTOP.R2L.StdTryReserveExactContents)
    (hAlloc : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (ready : Ready)
    (domain : host_commitment.EncodingDomain) (hdom : DomainValuesOk domain)
    (hdom_lv : DomainLevelsOk domain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (hmsg_len : messages0.val.length = 29)
    (g_arr : Array aspis_core.field.QM31 1024#usize)
    (hg_can : ∀ r < 1024, PVQM31.CanonQM31 g_arr.val[r]!)
    (hs : List Q4) (u : Nat) :
    ∃ (w0 w1 : alloc.vec.Vec aspis_core.field.QM31),
      s57EncodeC2 domain messages0 g_arr (restrictReady ready) hs u =
        (List.finRange 4).flatMap (fun s =>
          laneWordBytes (.Secure w0) 26#usize (4 * u + s.val) ++
          laneWordBytes (.Secure w1) 27#usize (4 * u + s.val)) ∧
      (∀ u' < 2 ^ 18, ∀ s : Fin 4, PVQM31.CanonQM31 w0.val[4 * u' + s.val]! ∧
        absQM31 w0.val[4 * u' + s.val]! =
          circleEval (fun i : Fin (4 * 256) =>
            absQM31 (q4ToQM31 (hs.getD (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val Semantic.zero)))
            (Native.domain (4 * u' + s.val)).1 (Native.domain (4 * u' + s.val)).2) ∧
      (∀ u' < 2 ^ 18, ∀ s : Fin 4, PVQM31.CanonQM31 w1.val[4 * u' + s.val]! ∧
        absQM31 w1.val[4 * u' + s.val]! =
          circleEval (fun i : Fin (4 * 256) =>
            absQM31 g_arr.val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!)
            (Native.domain (4 * u' + s.val)).1 (Native.domain (4 * u' + s.val)).2) := by
  have platform : I1.PlatformWord64 := guard2.platform
  let h1 := q4ListToArray1024 hs
  have hh1_at : ∀ r < 1024, h1.val[r]! = q4ToQM31 (hs.getD r Semantic.zero) :=
    q4ListToArray1024_getElem! hs
  obtain ⟨v1, lanes, words, msgOut, hv1_len, hv1_26, hv1_27, hlanes_val, henc_ok, hs57_eq⟩ :=
    s57EncodeC2_exec_step_exact guard2 hAlloc ready domain hdom_lv hdom_xy messages0 hmsg_len g_arr hg_can hs u
  have hdv_eq : (alloc.vec.Vec.deref v1).val = v1.val := by simp [alloc.vec.Vec.deref]
  have hdl_eq : (alloc.vec.Vec.deref lanes).val = [26#usize, 27#usize] := by
    simpa [alloc.vec.Vec.deref] using hlanes_val
  obtain ⟨_, ⟨w0, hw0_eq, _, hw0_val⟩, ⟨w1, hw1_eq, _, hw1_val⟩⟩ :=
    encode_lanes_c2_val platform contents domain hdom (alloc.vec.Vec.deref v1)
      (by rw [hdv_eq]; exact hv1_len) (alloc.vec.Vec.deref lanes) hdl_eq
      (fun r hr => by
        rw [hdv_eq, hv1_26, wideLaneOfQM31_getElem! h1 hr]
        rw [list_getElem!_irrel_qm31 h1.val r (by rw [h1.property, usize_1024_val_any]; exact hr) _ inferInstance]
        rw [hh1_at r hr]; exact q4ToQM31_canon _)
      (fun r hr => by
        rw [hdv_eq, hv1_27, wideLaneOfQM31_getElem! g_arr hr]
        rw [list_getElem!_irrel_qm31 g_arr.val r (by rw [g_arr.property, usize_1024_val_any]; exact hr) _ inferInstance]
        exact hg_can r hr)
      words msgOut henc_ok
  refine ⟨w0, w1, ?_, fun u' hu' s => ?_, fun u' hu' s => ?_⟩
  · rw [hs57_eq]
    unfold fibreModelBytes
    have hdw_eq : (alloc.vec.Vec.deref words).val = words.val := by simp [alloc.vec.Vec.deref]
    rw [hdw_eq, hdl_eq]
    refine List.flatMap_congr fun s _ => ?_
    have hr2 : List.range 2 = [0, 1] := rfl
    simp only [List.length_cons, List.length_nil, Nat.zero_add, hr2, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    change laneWordBytes words.val[0]! 26#usize (4 * u + s.val) ++
        laneWordBytes words.val[1]! 27#usize (4 * u + s.val) = _
    rw [hw0_eq, hw1_eq]
  · obtain ⟨hc0, hv0⟩ := hw0_val u' hu' s
    refine ⟨hc0, ?_⟩
    rw [hv0]
    refine congrArg (fun f => circleEval f (Native.domain (4 * u' + s.val)).1 (Native.domain (4 * u' + s.val)).2) (funext fun i => ?_)
    rw [hdv_eq, hv1_26, wideLaneOfQM31_getElem! h1 (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt]
    rw [list_getElem!_irrel_qm31 h1.val _ (by rw [h1.property, usize_1024_val_any]; exact (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt) _ inferInstance]
    rw [hh1_at _ (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt]
    rfl
  · obtain ⟨hc1, hv1⟩ := hw1_val u' hu' s
    refine ⟨hc1, ?_⟩
    rw [hv1]
    refine congrArg (fun f => circleEval f (Native.domain (4 * u' + s.val)).1 (Native.domain (4 * u' + s.val)).2) (funext fun i => ?_)
    rw [hdv_eq, hv1_27, wideLaneOfQM31_getElem! g_arr (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt]
    rw [list_getElem!_irrel_qm31 g_arr.val _ (by rw [g_arr.property, usize_1024_val_any]; exact (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt) _ inferInstance]
    rfl

/-- **Stage 6 C2 Fibre Encoder Correspondence (`s57EncodeC2_eq_encodeC223`)**:
For every length-1024 helper list `hs` and every leaf index `u < 2^18`, `s57EncodeC2` equals
`encodeC223` on the SAME `ready`, `domain`, `messages0`, and `g_arr`. -/
theorem s57EncodeC2_eq_encodeC223_exact
    (guard2 : GuardLibraryRows2)
    (contents : PTOP.R2L.StdTryReserveExactContents)
    (hAlloc : NativeAllocationSuccess Stage57ExactAllocRequirements)
    (g : PTOP.SpecAttempt.Public MF FieldInstance54.WideE (SemanticChallenges22 MF) 10 64 22)
    (hg_order : g.order = TracePhysP.coefficientChart)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (hphys : layout.phys = TracePhysP.physEquiv)
    (pre : Columns MF 10) (index : Nat) (variant : R0P.Variant)
    (ready : Ready)
    (domain : host_commitment.EncodingDomain) (hdom : DomainValuesOk domain)
    (hdom_lv : DomainLevelsOk domain)
    (hdom_xy : domain.xy.val.length = 2 ^ 18)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (hmsg_len : messages0.val.length = 29)
    (g_arr : Array aspis_core.field.QM31 1024#usize)
    (hg_can : ∀ r < 1024, PVQM31.CanonQM31 g_arr.val[r]!)
    (hg_model : ∀ r : Fin 1024,
      MRep (qm31ToQ4 g_arr.val[r.val]!) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          (restrictReady21 ready) 0 0 27 (TracePhysP.physEquiv r))
    (hs : List Q4) (u : Nat) (hu : u < 2 ^ 18) :
    s57EncodeC2 domain messages0 g_arr (restrictReady ready) hs u =
      encodeC223 modelPivot g MBase layout MWords MTower MRep pre index variant
        Native.domain (restrictReady21 ready) hs u := by
  have h26v : (26#usize).val = 26 := rfl
  have h27v : (27#usize).val = 27 := rfl
  obtain ⟨w0, w1, hs57, hw0_val, hw1_val⟩ :=
    s57EncodeC2_eq_fibre_cb_exact guard2 contents hAlloc ready domain hdom hdom_lv hdom_xy messages0 hmsg_len
      g_arr hg_can hs u
  rw [hs57]
  unfold encodeC223
  refine List.flatMap_congr fun s _ => ?_
  unfold laneWordBytes rawQ23
  simp only [h26v, h27v, show ¬ (26 < 26) by omega, show ¬ (27 < 26) by omega, ↓reduceIte]
  obtain ⟨_, hv0⟩ := hw0_val u hu s
  obtain ⟨_, hv1⟩ := hw1_val u hu s
  set px := (Native.domain (4 * u + s.val)).1
  set py := (Native.domain (4 * u + s.val)).2
  have hce0 : circleEval (fun i : Fin (4 * 256) =>
        absQM31 (q4ToQM31 (hs.getD (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val Semantic.zero))) px py =
      circleL px py
        (coefficient g.order (fun row => MRep (hs.getD (layout.phys.symm row).val Semantic.zero))) := by
    refine Eq.trans ?_
      (circleL_coeff_eq g.order (fun row => MRep (hs.getD (layout.phys.symm row).val Semantic.zero)) px py).symm
    refine congrArg (fun f => circleEval f px py) (funext fun i => ?_)
    rw [absQM31_q4ToQM31_eq_mrep, hg_order]
    have hord : TracePhysP.coefficientChart i = TracePhysP.physEquiv (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩) := rfl
    rw [hord, hphys, TracePhysP.physEquiv.symm_apply_apply]
  have hce1 : circleEval (fun i : Fin (4 * 256) =>
        absQM31 g_arr.val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!) px py =
      circleL px py
        (coefficient g.order
          (columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
            (restrictReady21 ready) 0 0 27)) := by
    refine Eq.trans ?_
      (circleL_coeff_eq g.order
        (columnsAt23 modelPivot g MBase layout MWords MTower pre index variant
          (restrictReady21 ready) 0 0 27) px py).symm
    refine congrArg (fun f => circleEval f px py) (funext fun i => ?_)
    rw [hg_order]
    have hord : TracePhysP.coefficientChart i = TracePhysP.physEquiv (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩) := rfl
    rw [hord, ← hg_model (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩)]
    exact (mrep_qm31ToQ4_eq_absQM31 _ (toGlueCanonQM31 (hg_can _ (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt))).symm
  congr 1
  · refine List.flatMap_congr fun k _ => ?_
    have hq := qm31_rep_limbs_val (w0.val[4 * u + s.val]!) k
    rw [hv0, hce0] at hq
    exact congrArg (fun n => le n 4) hq.symm
  · refine List.flatMap_congr fun k _ => ?_
    have hq := qm31_rep_limbs_val (w1.val[4 * u + s.val]!) k
    rw [hv1, hce1] at hq
    exact congrArg (fun n => le n 4) hq.symm


end CallbacksA1Exact

#print axioms stages5to7_to_stage8_values_clean_exact
#print axioms stage5_entry_relation_of_payment_exact
#print axioms s57EncodeC2_eq_encodeC223_exact

end AspisE2E.ExactAlloc
end
