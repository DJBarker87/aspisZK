import R2LRepairStage8
import QuickRealSatisfier

/-!
# Stage 8 Complete Opening Correspondence (`R2LRepairStage8Opening`)

Closes Work Order Item 4b:
1. `mkStage8ModelValues_eq_closedOpening6`: proves exact field-by-field arithmetic correspondence
   between `PTOP.R2L.S8.mkStage8ModelValues` and `PVSim.Causal.closedOpening6 (liftArith521
   (arithmetic523 ...))` on the SAME run (all 5 transcript payloads `p27..p31`, all 4 wide
   challenges `gamma, kappa, alpha0, alpha1`, `inactiveVal`, `c1bytesVal`, `wordModel`,
   `foldedRoot`, `foldedInput`, and `queries`).
2. `foldedEvents6` & `assemble8` readback lemmas: proves `leafData8`, `nodeData8`, `rootData8`,
   and `recordPayload` exact specs on `es := o.priorResult.priorCall.privateRun.events ++ op.tree`
   and `modelPub := assemble8 o op ch.queries`.
3. `prove_from_semantics_eq_closedOpening6_sameRun`: discharges ALL 20 `hch_*`, `hes_*`, and
   `hpub_*` hypotheses of `R2LRepairStage8.prove_from_semantics_outcome_eq_emittedNonDeg_final`
   on the SAME run (ZERO free `(ch, es, modelPub)` parameters!), equating the actual emitted
   `prover.prove_from_semantics oracleDigest PTOP.R2L.Asm3.nonDegenerateCheckInst ...` directly
   to the Stage 8 `closedOpening6` + `challenges7` + `realModelTraceGuard` / `realModelGuard4` /
   `realModelNonDegenerateCheck` + `assemble8` outcome across EVERY branch (`.queryExhausted`,
   `traceGuard = false`, `guard4 = false`, `NonDegenerate = false`, and `.published`).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

noncomputable section
namespace PTOP.R2L.Repair

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim PVSim.Round23 PVSim.Round23.Provenance PVSim.Prelude PVSim.Causal
open PTOP.R2L PTOP.R2L.Gm PTOP.R2L.C PTOP.R2L.Asm PTOP.R2L.Facts PTOP.R2L.Glue PTOP.R2L.X8
open PTOP.R2L.S57 PTOP.R2L.S8 PTOP.R2L.Join PTOP.R2L.Asm3 PTOP.QuickPin3
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P PTOP.ProtocolRecords PTOP.LateRowsPivot
open PTOP.Satisfier PTOP.QuickObligations ManySpend.Quick

attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩
local instance : Inhabited aspis_core.circle.SecureCirclePoint :=
  ⟨{ x := aspis_core.field.QM31.ZERO, y := aspis_core.field.QM31.ZERO }⟩

/-! ## 1. `RingHom` Commutation with `lineBasis` / `lineEval` / `circleEval` -/

private theorem lineBasis_map_ringHom {R S : Type*} [Field R] [Field S] (f : R →+* S) :
    ∀ (n : Nat) (x : R), f (PTOP.ProtocolRecords.lineBasis n x) =
      PTOP.ProtocolRecords.lineBasis n (f x) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x
    by_cases h0 : n = 0
    · subst h0
      unfold PTOP.ProtocolRecords.lineBasis
      simp
    · conv_lhs => unfold PTOP.ProtocolRecords.lineBasis
      conv_rhs => unfold PTOP.ProtocolRecords.lineBasis
      have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
      have hsub : f (2 * x * x - 1) = 2 * f x * f x - 1 := by
        simp [map_sub, map_mul, map_ofNat, map_one]
      simp only [h0, ↓reduceIte]
      split_ifs
      · rw [one_mul, one_mul, ih (n / 2) hdiv, hsub]
      · rw [map_mul, ih (n / 2) hdiv, hsub]

private theorem lineEval_map_ringHom {R S : Type*} [Field R] [Field S] (f : R →+* S)
    {n : Nat} (c : Fin n → R) (x : R) :
    f (PTOP.ProtocolRecords.lineEval c x) =
      PTOP.ProtocolRecords.lineEval (fun j => f (c j)) (f x) := by
  unfold PTOP.ProtocolRecords.lineEval
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, lineBasis_map_ringHom]

private theorem circleEval_map_ringHom {R S : Type*} [Field R] [Field S] (f : R →+* S)
    {n : Nat} (c : Fin (4 * n) → R) (x y : R) :
    f (PTOP.ProtocolRecords.circleEval c x y) =
      PTOP.ProtocolRecords.circleEval (fun j => f (c j)) (f x) (f y) := by
  unfold PTOP.ProtocolRecords.circleEval PTOP.ProtocolRecords.circleChannels
  have hsub : f (2 * x * x - 1) = 2 * f x * f x - 1 := by
    simp [map_sub, map_mul, map_ofNat, map_one]
  simp only [map_add, map_mul, lineEval_map_ringHom, hsub]

private theorem circleL_eq_circleEval {K : Type*} [Field K] (x y : K) (v : Fin (4 * 256) → K) :
    circleL x y v = PTOP.ProtocolRecords.circleEval (n := 256) v x y := rfl

/-! ## 2. Exact `realTemplate` Static Field Identities -/

private abbrev realG : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges :=
  realTemplate Compile.unissuedPublic

private theorem realG_order : realG.order = PTOP.TracePhysP.coefficientChart := rfl
private theorem realG_first : realG.first = fun i => ⟨i.val, by omega⟩ := rfl
private theorem realG_inactive :
    realG.inactive = (R0P.copyInactiveRows.image PTOP.GuardModel.physicalRow).erase
      (PTOP.GuardModel.physicalRow 0) := rfl
private theorem realG_shift : realG.shift = nativeShiftPin3 := rfl
private theorem realG_embedding :
    realG.embedding = algebraMap FieldInstance54.QM31 FieldInstance54.WideE := rfl
private theorem realG_node (idx : Nat) :
    realG.node idx =
      algebraMap FieldInstance54.QM31 FieldInstance54.WideE
        ((2 : FieldInstance54.QM31) *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (PTOP.Satisfier.Native.circlePower idx).re *
          algebraMap FieldInstance54.M31 FieldInstance54.QM31 (PTOP.Satisfier.Native.circlePower idx).re - 1) := by
  change Compile.interpolationNode idx = _
  unfold Compile.interpolationNode Compile.wideEmbedding PTOP.Satisfier.Native.queryPoint
  rfl

private theorem realG_pivot_not_mem : PTOP.TraceModelP.physicalRow 0 ∉ realG.inactive := by
  rw [realG_inactive]
  exact Finset.notMem_erase _ _

private theorem s8Rep54_eq_realRep : s8Rep54 = realRep := rfl
private theorem ext54_eq_satExt : FieldInstanceVb.ext54 = PTOP.Satisfier.ext := rfl

private theorem sourceIssued_eq_realIssued (ch : PublicChallenges7) :
    PTOP.GuardModel.sourceIssued realG s8Rep54 FieldInstanceVb.ext54
      PTOP.Satisfier.Native.queryPoint Compile.nativeFoldPoint ch =
    ManySpend.Quick.realIssued ch := rfl

private theorem blockAnswers5_row (H : Hash) (s : State) (r : Nat) (p : Bytes) :
    (blockAnswers5 H s r p).row = r := rfl

private theorem blockAnswers5_payload (H : Hash) (s : State) (r : Nat) (p : Bytes) :
    (blockAnswers5 H s r p).payload = p := rfl

private theorem queryAnswers5_payload (H : Hash) (s : State) (p : Bytes) :
    (queryAnswers5 H s p).payload = p := rfl

private theorem s8_foldedInput_payload (H : Hash) (ctx : Context) (saltSeed : State)
    (wordModel : Vector5 (2 ^ 18)) (v : Nat) :
    (s8_foldedInput H ctx saltSeed wordModel).payload v =
      if hv : v < 2 ^ 16 then
        (PTOP.ComposeArithmetic23P.encodeE23 (fun j : Fin 4 => wordModel ⟨4 * v + j.val, by omega⟩)).1
      else List.replicate 128 0 := rfl

private theorem s8_foldedInput_salt (H : Hash) (ctx : Context) (saltSeed : State)
    (wordModel : Vector5 (2 ^ 18)) :
    (s8_foldedInput H ctx saltSeed wordModel).salt =
      answerAt ((List.range (2 ^ 18)).map fun i => answer H (saltFrame H ctx saltSeed 0x72 i)) := by
  dsimp only [s8_foldedInput]

private theorem s8_foldedInput_payload_lt (H : Hash) (ctx : Context) (saltSeed : State)
    (wordModel : Vector5 (2 ^ 18)) (v : Nat) (hv : v < 2 ^ 16) :
    (s8_foldedInput H ctx saltSeed wordModel).payload v =
      (PTOP.ComposeArithmetic23P.encodeE23 (fun j : Fin 4 => wordModel ⟨4 * v + j.val, by omega⟩)).1 := by
  rw [s8_foldedInput_payload]
  split_ifs
  rfl

private theorem s8_foldedInput_attempt (H : Hash) (ctx : Context) (saltSeed : State)
    (wordModel : Vector5 (2 ^ 18)) :
    (s8_foldedInput H ctx saltSeed wordModel).attempt = 0 := rfl

private theorem maskPivot_eq_phys0 : Compile.maskPivot = PTOP.TraceModelP.physicalRow 0 := rfl

private theorem issuedTraceRecord_order_eq (alpha : Array aspis_core.field.QM31 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (q : Array U32 22#usize) (hRev : ReverseBitsTotal) :
    (issuedTraceRecord realG alpha z q hRev).order = realG.order := rfl

private theorem issuedTraceRecord_first_eq (alpha : Array aspis_core.field.QM31 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (q : Array U32 22#usize) (hRev : ReverseBitsTotal) :
    (issuedTraceRecord realG alpha z q hRev).first = realG.first := rfl

private theorem issuedTraceRecord_inactive_eq (alpha : Array aspis_core.field.QM31 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (q : Array U32 22#usize) (hRev : ReverseBitsTotal) :
    (issuedTraceRecord realG alpha z q hRev).inactive = realG.inactive :=
  PTOP.QuickPin3.earlyInactive_eq_template

private theorem issuedTraceRecord_shift_eq (alpha : Array aspis_core.field.QM31 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (q : Array U32 22#usize) (hRev : ReverseBitsTotal) :
    (issuedTraceRecord realG alpha z q hRev).shift = realG.shift :=
  PTOP.QuickPin3.earlyShift_eq_native

attribute [local irreducible] R0P.copyInactiveRows realTemplate PTOP.TraceModelP.elig PTOP.TraceModelP.depR

private theorem issuedTraceRecord_alpha_eq (_platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (hRev : ReverseBitsTotal) :
    (issuedTraceRecord realG built.alpha built.z (Array.repeat 22#usize 0#u32) hRev).alpha =
      fun i : Fin 10 => s8Rep54 (m5.alpha.getD i.val Semantic.zero) := by
  have hlen : built.alpha.val.length = 10 := by
    rw [built.alpha.property]; rfl
  funext i
  unfold issuedTraceRecord issuedEarlyRecord
  dsimp only
  have hq := hI.alpha_eq i
  have hlt : i.val < built.alpha.val.length := by omega
  have hget : ∀ (inst : Inhabited aspis_core.field.QM31),
      @getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31
        (fun l j => j < l.length) List.instGetElem?NatLtLength inst built.alpha.val i.val =
      built.alpha.val[i.val]'hlt := fun inst => by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  rw [hget _] at hq
  rw [hget _]
  have hgetD : m5.alpha[i.val]! = m5.alpha.getD i.val Semantic.zero := by
    simp only [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rfl
  rw [hgetD] at hq
  exact PTOP.R2L.S8.absQ_eq_rep54_of_qm31EqQ4 hq

private theorem issuedTraceRecord_zx_eq (_platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (hRev : ReverseBitsTotal) :
    (issuedTraceRecord realG built.alpha built.z (Array.repeat 22#usize 0#u32) hRev).zx =
      fun i : Fin 2 => s8Rep54 (if i = 0 then m5.z0.1 else m5.z1.1) := by
  have hlen : built.z.val.length = 2 := by
    rw [built.z.property]; rfl
  funext i
  fin_cases i
  · change iota (absQM31 (built.z.val[0]'(by omega)).x) = s8Rep54 m5.z0.1
    have hq := hI.z0_eq.1
    have hget : built.z.val[0]! = built.z.val[0]'(by omega) := by
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < built.z.val.length), Option.getD_some]
    rw [hget] at hq
    exact PTOP.R2L.S8.absQ_eq_rep54_of_qm31EqQ4 hq
  · change iota (absQM31 (built.z.val[1]'(by omega)).x) = s8Rep54 m5.z1.1
    have hq := hI.z1_eq.1
    have hget : built.z.val[1]! = built.z.val[1]'(by omega) := by
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 1 < built.z.val.length), Option.getD_some]
    rw [hget] at hq
    exact PTOP.R2L.S8.absQ_eq_rep54_of_qm31EqQ4 hq

private theorem issuedTraceRecord_zy_eq (_platform : I1.PlatformWord64)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    {m5 : Material5} {semState : State} {ctx : Context} {saltSeed : State}
    {o : Result6} {columnsModel : Fin 29 → Fin 1024 → E5}
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (hRev : ReverseBitsTotal) :
    (issuedTraceRecord realG built.alpha built.z (Array.repeat 22#usize 0#u32) hRev).zy =
      fun i : Fin 2 => s8Rep54 (if i = 0 then m5.z0.2 else m5.z1.2) := by
  have hlen : built.z.val.length = 2 := by
    rw [built.z.property]; rfl
  funext i
  fin_cases i
  · change iota (absQM31 (built.z.val[0]'(by omega)).y) = s8Rep54 m5.z0.2
    have hq := hI.z0_eq.2
    have hget : built.z.val[0]! = built.z.val[0]'(by omega) := by
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < built.z.val.length), Option.getD_some]
    rw [hget] at hq
    exact PTOP.R2L.S8.absQ_eq_rep54_of_qm31EqQ4 hq
  · change iota (absQM31 (built.z.val[1]'(by omega)).y) = s8Rep54 m5.z1.2
    have hq := hI.z1_eq.2
    have hget : built.z.val[1]! = built.z.val[1]'(by omega) := by
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 1 < built.z.val.length), Option.getD_some]
    rw [hget] at hq
    exact PTOP.R2L.S8.absQ_eq_rep54_of_qm31EqQ4 hq

/-! ## 3. Exact Arithmetic Correspondence: `mkStage8ModelValues` ↔ `closedOpening6` -/

attribute [local irreducible] PTOP.ProtocolRecords.circleEval PTOP.ProtocolRecords.lineEval
  PTOP.ProtocolRecords.round PTOP.ProtocolRecords.fold PTOP.ProtocolRecords.dual
  PTOP.ComposeArithmetic23P.arithmeticColumns23
  PTOP.ComposeArithmetic23P.encodeE23
  PVSim.Causal.blockAnswers5 PVSim.Causal.queryAnswers5
  PVSim.Causal.foldedRoot6 PVSim.Causal.foldedEvents6
  PVSim.Causal.gammaSample5 PVSim.Causal.ordinarySample5
  PTOP.GuardModel.traceGuard PTOP.GuardModel.guard4Fixed PTOP.GuardModel.NonDegenerate
  PTOP.GuardModel.sourceIssued PTOP.R2L.S8.compactPayload PTOP.R2L.S8.s8_foldedInput

private theorem closedOpening6_steps_eq {C : Type} (a : Arith5 C) (m5 : Material5)
    (x : Public) (H : Hash) (semState : State) (attempt : Nat) (ctx : Context) (saltSeed : State)
    (p27 p28 p29 p30 p31 : Bytes)
    (gamma kappa alpha0 alpha1 : E5)
    (w : Vector5 1024) (word : Vector5 (2 ^ 18))
    (dModel : PModel.Input)
    (hp27 : (a.encode (a.y1 (a.columns (restrictMaterial5 m5)) (restrictMaterial5 m5).z1)).1 = p27)
    (hgamma : gammaSample5 (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 p27).squeezed = gamma)
    (hp28 : (a.encode (fun _ : Fin 1 => a.inactive (a.batch (a.columns (restrictMaterial5 m5)) gamma) (restrictMaterial5 m5))).1 = p28)
    (hkappa : ordinarySample5 (blockAnswers5 H (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 p27).advanced 28 p28).squeezed = kappa)
    (hw : a.weights (restrictMaterial5 m5) kappa = some w)
    (hp29 : (a.encode (a.round (a.batch (a.columns (restrictMaterial5 m5)) gamma) w)).1 = p29)
    (halpha0 : ordinarySample5 (blockAnswers5 H (blockAnswers5 H (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 p27).advanced 28 p28).advanced 29 p29).squeezed = alpha0)
    (heval : a.evaluate (a.fold (n := 256) (a.batch (a.columns (restrictMaterial5 m5)) gamma) alpha0 false) = some word)
    (hd :
      (⟨attempt, fun i => (foldedPayload5 a word i).1,
        answerAt ((List.range (2 ^ 18)).map fun i => answer H (saltFrame H ctx saltSeed 0x72 i))⟩ : PModel.Input) =
        dModel)
    (hp30 :
      bytes (foldedRoot6 x H dModel 18) ++
        (a.encode (a.round (a.fold (n := 256) (a.batch (a.columns (restrictMaterial5 m5)) gamma) alpha0 false)
          (a.fold (n := 256) w alpha0 true))).1 = p30)
    (halpha1 : ordinarySample5 (blockAnswers5 H (blockAnswers5 H (blockAnswers5 H (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 p27).advanced 28 p28).advanced 29 p29).advanced 30 p30).squeezed = alpha1)
    (hp31 : (a.encode (a.fold (n := 64) (a.fold (n := 256) (a.batch (a.columns (restrictMaterial5 m5)) gamma) alpha0 false) alpha1 false)).1 = p31) :
    let s0 := H (OpeningFrame5.start 2 semState).address
    let g0 := blockAnswers5 H s0 27 p27
    let k0 := blockAnswers5 H g0.advanced 28 p28
    let b0 := blockAnswers5 H k0.advanced 29 p29
    let b1 := blockAnswers5 H b0.advanced 30 p30
    let qr := queryAnswers5 H b1.advanced p31
    let op := closedOpening6 a m5 x H 2 semState attempt ctx saltSeed
    op.first = [g0, k0, b0] ∧
    op.second = some b1 ∧
    op.queries = some qr ∧
    op.tree = foldedEvents6 x H dModel 18 ∧
    op.cut = (match qr.outcome with | .exhausted _ => .queryExhausted | .accepted _ _ => .success) ∧
    op.rho = (match qr.outcome with | .exhausted _ => none | .accepted _ st => some (blockAnswers5 H st 32 [])) := by
  dsimp only
  unfold closedOpening6
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [hp27, hgamma, hp28, hkappa, hw]
  dsimp only
  rw [hp29, halpha0, heval]
  dsimp only
  rw [hd, hp30, halpha1, hp31]
  cases (queryAnswers5 H (blockAnswers5 H (blockAnswers5 H (blockAnswers5 H (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27 p27).advanced 28 p28).advanced 29 p29).advanced 30 p30).advanced p31).outcome <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3a. Modular Free-Variable Arithmetic Lemmas (Zero `mkStage8ModelValues` Unfolding) -/

private theorem arith_p27_eq
    (layout : TraceLayoutObligation23 Compile.maskPivot realG
      (PTOP.TraceModelP.elig Compile.maskPivot realG)
      (PTOP.TraceModelP.depR Compile.maskPivot realG))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (m5 : Material5) (columnsModel : Fin 29 → Fin 1024 → E5)
    (hcols : ∀ (l : Fin 29) (j : Fin 1024),
      FieldInstanceVb.ext54 (columnsModel l j) =
        realG.embedding
          ((arithmeticColumns23 Compile.maskPivot realG PTOP.Satisfier.base layout
            PTOP.Satisfier.words PTOP.Satisfier.tower realRep pre index variant
            (restrictOpening21 (restrictMaterial5 m5)).material).1 l (PTOP.TracePhysP.physEquiv j))) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    (a5.encode (a5.y1 (a5.columns (restrictMaterial5 m5)) (restrictMaterial5 m5).z1)).1 =
      s8_p27 m5 columnsModel := by
  intro a5
  let C := a5.columns (restrictMaterial5 m5)
  change (PTOP.ComposeArithmetic23P.encodeE23 (fun l : Fin 29 =>
    PTOP.Satisfier.ext.symm (realG.embedding
      (circleL (realRep m5.z1.1) (realRep m5.z1.2) (coefficient realG.order (C l)))))).1 =
    s8_p27 m5 columnsModel
  unfold s8_p27
  refine congrArg (fun f => (PTOP.ComposeArithmetic23P.encodeE23 f).1) (funext fun l => ?_)
  rw [← ext54_eq_satExt, ← s8Rep54_eq_realRep]
  apply congrArg FieldInstanceVb.ext54.symm
  rw [circleL_eq_circleEval, realG_embedding, circleEval_map_ringHom]
  refine congrArg (fun v => PTOP.ProtocolRecords.circleEval (n := 256) v _ _) (funext fun j => ?_)
  rw [← realG_embedding]
  exact (s8_cVals_eq_coeff realG realG_order realG_embedding columnsModel C hcols l j).symm

private theorem arith_batch_eq
    (layout : TraceLayoutObligation23 Compile.maskPivot realG
      (PTOP.TraceModelP.elig Compile.maskPivot realG)
      (PTOP.TraceModelP.depR Compile.maskPivot realG))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (m5 : Material5) (columnsModel : Fin 29 → Fin 1024 → E5)
    (hcols : ∀ (l : Fin 29) (j : Fin 1024),
      FieldInstanceVb.ext54 (columnsModel l j) =
        realG.embedding
          ((arithmeticColumns23 Compile.maskPivot realG PTOP.Satisfier.base layout
            PTOP.Satisfier.words PTOP.Satisfier.tower realRep pre index variant
            (restrictOpening21 (restrictMaterial5 m5)).material).1 l (PTOP.TracePhysP.physEquiv j)))
    (gamma : E5) (j : Fin 1024) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    FieldInstanceVb.ext54 (a5.batch (a5.columns (restrictMaterial5 m5)) gamma j) =
      s8_qVals gamma columnsModel j := by
  intro a5
  let C := a5.columns (restrictMaterial5 m5)
  change FieldInstanceVb.ext54 (PTOP.Satisfier.ext.symm
    (batchedLift realG.order realG.embedding (PTOP.Satisfier.ext gamma) C j)) = _
  rw [← ext54_eq_satExt, FieldInstanceVb.ext54.apply_symm_apply]
  exact (s8_qVals_eq_batch realG realG_order realG_embedding columnsModel C hcols gamma j).symm

private theorem arith_p28_eq
    (layout : TraceLayoutObligation23 Compile.maskPivot realG
      (PTOP.TraceModelP.elig Compile.maskPivot realG)
      (PTOP.TraceModelP.depR Compile.maskPivot realG))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (m5 : Material5) (columnsModel : Fin 29 → Fin 1024 → E5)
    (c0 : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (hc0_inact : c0.inactive = realG.inactive)
    (gamma : E5) (q : Vector5 1024)
    (hq_ext : ∀ j : Fin 1024, FieldInstanceVb.ext54 (q j) = s8_qVals gamma columnsModel j) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    (a5.encode (fun _ : Fin 1 => a5.inactive q (restrictMaterial5 m5))).1 =
      s8_p28 c0 gamma columnsModel := by
  intro a5
  change (PTOP.ComposeArithmetic23P.encodeE23 (fun _ : Fin 1 =>
    PTOP.Satisfier.ext.symm (∑ j : Fin 1024, PTOP.Satisfier.ext (q j) *
      realG.embedding (rawVector realG.order (inactiveLAt Compile.maskPivot realG.inactive) j)))).1 =
    s8_p28 c0 gamma columnsModel
  unfold s8_p28 s8_inactiveVal
  refine congrArg (fun f => (PTOP.ComposeArithmetic23P.encodeE23 f).1) (funext fun _ => ?_)
  rw [← ext54_eq_satExt]
  apply congrArg FieldInstanceVb.ext54.symm
  apply Finset.sum_congr rfl
  intro j _
  rw [hq_ext j, realG_embedding, maskPivot_eq_phys0,
    rawWeightModel_zero_eq_rawVector c0 realG realG_order hc0_inact realG_pivot_not_mem j]

private theorem arith_weights_eq
    (layout : TraceLayoutObligation23 Compile.maskPivot realG
      (PTOP.TraceModelP.elig Compile.maskPivot realG)
      (PTOP.TraceModelP.depR Compile.maskPivot realG))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (haw : ∀ m k, aw m k = true)
    (m5 : Material5)
    (c0 : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (hc0_order : c0.order = realG.order)
    (hc0_first : c0.first = realG.first)
    (hc0_inact : c0.inactive = realG.inactive)
    (hc0_shift : c0.shift = realG.shift)
    (hc0_alpha : c0.alpha = fun i => s8Rep54 (m5.alpha.getD i.val Semantic.zero))
    (hc0_zx : c0.zx = fun i => s8Rep54 (if i = 0 then m5.z0.1 else m5.z1.1))
    (hc0_zy : c0.zy = fun i => s8Rep54 (if i = 0 then m5.z0.2 else m5.z1.2))
    (kappa : E5) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    ∃ w, a5.weights (restrictMaterial5 m5) kappa = some w ∧
      ∀ j : Fin 1024, FieldInstanceVb.ext54 (w j) = s8_wVals c0 kappa j := by
  intro a5
  let m21 := restrictOpening21 (restrictMaterial5 m5)
  refine ⟨fun j => PTOP.Satisfier.ext.symm
      (PTOP.SpecAttemptPivot.weights Compile.maskPivot (openingPublic23 realG realRep m21
        (PTOP.Satisfier.ext kappa)) j), ?_, ?_⟩
  · change (if aw m21 kappa then some _ else none) = some _
    rw [haw m21 kappa]; rfl
  · intro j
    rw [← ext54_eq_satExt, FieldInstanceVb.ext54.apply_symm_apply]
    unfold PTOP.SpecAttemptPivot.weights s8_wVals
    apply Finset.sum_congr rfl
    intro kind _
    congr 1
    change realG.embedding (rawVector realG.order (PTOP.LateRowsPivot.functionals realG.order realG.first
      Compile.maskPivot realG.inactive (fun i => realRep (m21.alpha.getD i.val Semantic.zero)) realG.shift
      (fun i => realRep (if i = 0 then m21.z0.1 else m21.z1.1))
      (fun i => realRep (if i = 0 then m21.z0.2 else m21.z1.2)) kind) j) = _
    rw [realG_embedding, ← s8Rep54_eq_realRep]
    exact congrArg (algebraMap FieldInstance54.QM31 FieldInstance54.WideE)
      (rawWeightModel_eq_functionals c0 realG m21 realG_order hc0_order hc0_first
        hc0_inact realG_pivot_not_mem hc0_shift hc0_alpha hc0_zx hc0_zy kind j).symm

private theorem arith_p29_eq
    (layout : TraceLayoutObligation23 Compile.maskPivot realG
      (PTOP.TraceModelP.elig Compile.maskPivot realG)
      (PTOP.TraceModelP.depR Compile.maskPivot realG))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (columnsModel : Fin 29 → Fin 1024 → E5)
    (c0 : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (gamma kappa : E5) (q w : Vector5 1024)
    (hq_ext : ∀ j : Fin 1024, FieldInstanceVb.ext54 (q j) = s8_qVals gamma columnsModel j)
    (hw_ext : ∀ j : Fin 1024, FieldInstanceVb.ext54 (w j) = s8_wVals c0 kappa j) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    (a5.encode (a5.round q w)).1 = s8_p29 c0 gamma kappa columnsModel := by
  intro a5
  change (PTOP.ComposeArithmetic23P.encodeE23 (roundE23 PTOP.Satisfier.ext q w)).1 =
    s8_p29 c0 gamma kappa columnsModel
  unfold roundE23 s8_p29
  have hdiv : (1024 : Nat) = 4 * (1024 / 4) := rfl
  split_ifs
  refine congrArg (fun f => (PTOP.ComposeArithmetic23P.encodeE23 f).1) (funext fun r => ?_)
  rw [← ext54_eq_satExt]
  apply congrArg FieldInstanceVb.ext54.symm
  have hwf : (fun i : Fin (4 * 256) => FieldInstanceVb.ext54 (w (Fin.cast hdiv.symm i))) =
      s8_wVals c0 kappa := funext fun i => hw_ext i
  have hqf : (fun i : Fin (4 * 256) => FieldInstanceVb.ext54 (q (Fin.cast hdiv.symm i))) =
      s8_qVals gamma columnsModel := funext fun i => hq_ext i
  rw [hwf, hqf]

private theorem arith_fold_eq
    (layout : TraceLayoutObligation23 Compile.maskPivot realG
      (PTOP.TraceModelP.elig Compile.maskPivot realG)
      (PTOP.TraceModelP.depR Compile.maskPivot realG))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (columnsModel : Fin 29 → Fin 1024 → E5)
    (gamma alpha0 : E5) (q : Vector5 1024)
    (hq_ext : ∀ j : Fin 1024, FieldInstanceVb.ext54 (q j) = s8_qVals gamma columnsModel j)
    (d : Fin 256) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    FieldInstanceVb.ext54 (a5.fold q alpha0 false d) =
      PTOP.ProtocolRecords.fold (n := 256) (FieldInstanceVb.ext54 alpha0)
        (s8_qVals gamma columnsModel) d := by
  intro a5
  change FieldInstanceVb.ext54 (PTOP.Satisfier.ext.symm
    (PTOP.ProtocolRecords.fold (n := 256) (PTOP.Satisfier.ext alpha0)
      (fun i => PTOP.Satisfier.ext (q i)) d)) = _
  rw [← ext54_eq_satExt, FieldInstanceVb.ext54.apply_symm_apply]
  exact congrArg (fun f => PTOP.ProtocolRecords.fold (n := 256) (FieldInstanceVb.ext54 alpha0) f d)
    (funext hq_ext)

private theorem arith_dual_eq
    (layout : TraceLayoutObligation23 Compile.maskPivot realG
      (PTOP.TraceModelP.elig Compile.maskPivot realG)
      (PTOP.TraceModelP.depR Compile.maskPivot realG))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (c0 : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (kappa alpha0 : E5) (w : Vector5 1024)
    (hw_ext : ∀ j : Fin 1024, FieldInstanceVb.ext54 (w j) = s8_wVals c0 kappa j)
    (d : Fin 256) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    FieldInstanceVb.ext54 (a5.fold w alpha0 true d) =
      PTOP.ProtocolRecords.dual (n := 256) (FieldInstanceVb.ext54 alpha0)
        (s8_wVals c0 kappa) d := by
  intro a5
  change FieldInstanceVb.ext54 (PTOP.Satisfier.ext.symm
    (PTOP.ProtocolRecords.dual (n := 256) (PTOP.Satisfier.ext alpha0)
      (fun i => PTOP.Satisfier.ext (w i)) d)) = _
  rw [← ext54_eq_satExt, FieldInstanceVb.ext54.apply_symm_apply]
  exact congrArg (fun f => PTOP.ProtocolRecords.dual (n := 256) (FieldInstanceVb.ext54 alpha0) f d)
    (funext hw_ext)

private theorem arith_eval_eq
    (layout : TraceLayoutObligation23 Compile.maskPivot realG
      (PTOP.TraceModelP.elig Compile.maskPivot realG)
      (PTOP.TraceModelP.depR Compile.maskPivot realG))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (hae : ∀ q, ae q = true)
    (columnsModel : Fin 29 → Fin 1024 → E5)
    (gamma alpha0 : E5) (q1 : Vector5 256)
    (hq1_ext : ∀ d : Fin 256, FieldInstanceVb.ext54 (q1 d) =
      PTOP.ProtocolRecords.fold (n := 256) (FieldInstanceVb.ext54 alpha0)
        (s8_qVals gamma columnsModel) d) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    a5.evaluate q1 = some (s8_wordModel gamma alpha0 columnsModel PTOP.Satisfier.Native.node) := by
  intro a5
  change (if ae q1 then some (fun i : Fin (2 ^ 18) => PTOP.Satisfier.ext.symm
    (PTOP.ProtocolRecords.lineEval (fun j => PTOP.Satisfier.ext (q1 j)) (PTOP.Satisfier.Native.node i.val)))
    else none) = some (s8_wordModel gamma alpha0 columnsModel PTOP.Satisfier.Native.node)
  rw [hae q1]
  simp only [↓reduceIte, Option.some.injEq]
  unfold s8_wordModel
  funext i
  rw [← ext54_eq_satExt]
  exact congrArg FieldInstanceVb.ext54.symm
    (congrArg (fun f => PTOP.ProtocolRecords.lineEval f (PTOP.Satisfier.Native.node i.val)) (funext hq1_ext))

private theorem arith_c1bytes_eq
    (layout : TraceLayoutObligation23 Compile.maskPivot realG
      (PTOP.TraceModelP.elig Compile.maskPivot realG)
      (PTOP.TraceModelP.depR Compile.maskPivot realG))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (columnsModel : Fin 29 → Fin 1024 → E5)
    (c0 : PTOP.GuardModel.Public PTOP.GuardModel.SourceChallenges)
    (gamma kappa alpha0 : E5) (q1 w1 : Vector5 256)
    (hq1_ext : ∀ d : Fin 256, FieldInstanceVb.ext54 (q1 d) =
      PTOP.ProtocolRecords.fold (n := 256) (FieldInstanceVb.ext54 alpha0)
        (s8_qVals gamma columnsModel) d)
    (hw1_ext : ∀ d : Fin 256, FieldInstanceVb.ext54 (w1 d) =
      PTOP.ProtocolRecords.dual (n := 256) (FieldInstanceVb.ext54 alpha0)
        (s8_wVals c0 kappa) d) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    (a5.encode (a5.round q1 w1)).1 = s8_c1bytes c0 gamma kappa alpha0 columnsModel := by
  intro a5
  change (PTOP.ComposeArithmetic23P.encodeE23 (roundE23 PTOP.Satisfier.ext q1 w1)).1 =
    s8_c1bytes c0 gamma kappa alpha0 columnsModel
  unfold roundE23 s8_c1bytes
  have hdiv : (256 : Nat) = 4 * (256 / 4) := rfl
  split_ifs
  refine congrArg (fun f => (PTOP.ComposeArithmetic23P.encodeE23 f).1) (funext fun r => ?_)
  rw [← ext54_eq_satExt]
  apply congrArg FieldInstanceVb.ext54.symm
  have hwf : (fun i : Fin (4 * 64) => FieldInstanceVb.ext54 (w1 (Fin.cast hdiv.symm i))) =
      PTOP.ProtocolRecords.dual (n := 256) (FieldInstanceVb.ext54 alpha0) (s8_wVals c0 kappa) :=
    funext fun i => hw1_ext i
  have hqf : (fun i : Fin (4 * 64) => FieldInstanceVb.ext54 (q1 (Fin.cast hdiv.symm i))) =
      PTOP.ProtocolRecords.fold (n := 256) (FieldInstanceVb.ext54 alpha0) (s8_qVals gamma columnsModel) :=
    funext fun i => hq1_ext i
  rw [hwf, hqf]

private theorem arith_p31_eq
    (layout : TraceLayoutObligation23 Compile.maskPivot realG
      (PTOP.TraceModelP.elig Compile.maskPivot realG)
      (PTOP.TraceModelP.depR Compile.maskPivot realG))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (columnsModel : Fin 29 → Fin 1024 → E5)
    (gamma alpha0 alpha1 : E5) (q1 : Vector5 256)
    (hq1_ext : ∀ d : Fin 256, FieldInstanceVb.ext54 (q1 d) =
      PTOP.ProtocolRecords.fold (n := 256) (FieldInstanceVb.ext54 alpha0)
        (s8_qVals gamma columnsModel) d) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    (a5.encode (a5.fold (n := 64) q1 alpha1 false)).1 = s8_p31 gamma alpha0 alpha1 columnsModel := by
  intro a5
  change (PTOP.ComposeArithmetic23P.encodeE23 (fun i : Fin 64 =>
    PTOP.Satisfier.ext.symm (PTOP.ProtocolRecords.fold (n := 64) (PTOP.Satisfier.ext alpha1)
      (fun j => PTOP.Satisfier.ext (q1 j)) i))).1 =
    s8_p31 gamma alpha0 alpha1 columnsModel
  unfold s8_p31
  refine congrArg (fun f => (PTOP.ComposeArithmetic23P.encodeE23 f).1) (funext fun i => ?_)
  rw [← ext54_eq_satExt]
  exact congrArg FieldInstanceVb.ext54.symm
    (congrArg (fun f => PTOP.ProtocolRecords.fold (n := 64) (FieldInstanceVb.ext54 alpha1) f i)
      (funext hq1_ext))

/-! ### 3b. Opaque `mkStage8ModelValues` Projection Lemmas (Prevents DAG Blowup in `isDefEq`) -/

section MVProjections
variable {Ch : Type} (H : Hash) (x : Public) (semState : State) (ctx : Context) (saltSeed : State)
  (m5 : Material5) (columnsModel : Fin 29 → Fin 1024 → E5)
  (domainNode : Nat → FieldInstance54.WideE) (c : PTOP.GuardModel.Public Ch)

private theorem mv_p27 :
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p27 =
      s8_p27 m5 columnsModel := rfl

private theorem mv_gamma :
    gammaSample5 (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27
      (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p27).squeezed =
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).gammaModel := rfl

private theorem mv_p28 :
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p28 =
      s8_p28 c (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).gammaModel
        columnsModel := rfl

private theorem mv_kappa :
    ordinarySample5 (blockAnswers5 H
      (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27
        (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p27).advanced
      28 (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p28).squeezed =
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).kappaModel := rfl

private theorem mv_p29 :
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p29 =
      s8_p29 c (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).gammaModel
        (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).kappaModel
        columnsModel := rfl

private theorem mv_alpha0 :
    ordinarySample5 (blockAnswers5 H
      (blockAnswers5 H
        (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27
          (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p27).advanced
        28 (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p28).advanced
      29 (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p29).squeezed =
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).alpha0Model := rfl

private theorem mv_wordModel :
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).wordModel =
      s8_wordModel (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).gammaModel
        (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).alpha0Model
        columnsModel domainNode := rfl

private theorem mv_foldedInput :
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).foldedInput =
      s8_foldedInput H ctx saltSeed
        (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).wordModel := rfl

private theorem mv_foldedRoot :
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).foldedRoot =
      foldedRoot6 x H
        (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).foldedInput 18 := rfl

private theorem mv_c1bytes :
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).c1bytesVal =
      s8_c1bytes c (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).gammaModel
        (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).kappaModel
        (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).alpha0Model
        columnsModel := rfl

private theorem mv_p30 :
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p30 =
      bytes (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).foldedRoot ++
        (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).c1bytesVal := rfl

private theorem mv_alpha1 :
    ordinarySample5 (blockAnswers5 H
      (blockAnswers5 H
        (blockAnswers5 H
          (blockAnswers5 H (H (OpeningFrame5.start 2 semState).address) 27
            (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p27).advanced
          28 (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p28).advanced
        29 (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p29).advanced
      30 (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p30).squeezed =
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).alpha1Model := rfl

private theorem mv_p31 :
    (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).p31 =
      s8_p31 (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).gammaModel
        (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).alpha0Model
        (mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel domainNode c).alpha1Model
        columnsModel := rfl

end MVProjections

private theorem arith_foldedPayload5_eq
    (layout : TraceLayoutObligation23 Compile.maskPivot realG
      (PTOP.TraceModelP.elig Compile.maskPivot realG)
      (PTOP.TraceModelP.depR Compile.maskPivot realG))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (H : Hash) (ctx : Context) (saltSeed : State) (wordModel : Vector5 (2 ^ 18)) (i : Nat) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    (foldedPayload5 a5 wordModel i).1 = (s8_foldedInput H ctx saltSeed wordModel).payload i := by
  intro a5
  unfold foldedPayload5
  rw [s8_foldedInput_payload]
  split_ifs <;> rfl

attribute [local irreducible] PTOP.R2L.S8.mkStage8ModelValues
  PTOP.R2L.S8.s8_p27 PTOP.R2L.S8.s8_p28 PTOP.R2L.S8.s8_p29 PTOP.R2L.S8.s8_p31
  PTOP.R2L.S8.s8_wordModel PTOP.R2L.S8.s8_c1bytes PTOP.R2L.S8.s8_inactiveVal
  PVSim.Causal.liftArith521 PTOP.ComposeArithmetic23P.arithmetic523

/-- Exact field-by-field correspondence between `mkStage8ModelValues` and
`closedOpening6 (liftArith521 (arithmetic523 ...))` on the SAME run. -/
theorem mkStage8ModelValues_eq_closedOpening6
    (platform : I1.PlatformWord64)
    (hRev : ReverseBitsTotal)
    (layout : TraceLayoutObligation23 Compile.maskPivot realG
      (PTOP.TraceModelP.elig Compile.maskPivot realG)
      (PTOP.TraceModelP.depR Compile.maskPivot realG))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (haw : ∀ m k, aw m k = true) (hae : ∀ q, ae q = true)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    {built : host_semantic.BuiltSemantics Hash}
    {backend : prover.Backend Hash}
    {reserved : ReservedStateOnlyAttemptSecrets}
    {context : StateOnlyHidingContext}
    (H : Hash) (x : Public)
    (m5 : Material5) (semState : State) (attempt : Nat) (ctx : Context) (saltSeed : State)
    (o : Result6) (columnsModel : Fin 29 → Fin 1024 → E5)
    (hI : Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed o columnsModel)
    (hcols : ∀ (l : Fin 29) (j : Fin 1024),
      FieldInstanceVb.ext54 (columnsModel l j) =
        realG.embedding
          ((arithmeticColumns23 Compile.maskPivot realG PTOP.Satisfier.base layout
            PTOP.Satisfier.words PTOP.Satisfier.tower realRep pre index variant
            (restrictOpening21 (restrictMaterial5 m5)).material).1 l (PTOP.TracePhysP.physEquiv j))) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    let c0 := issuedTraceRecord realG built.alpha built.z (Array.repeat 22#usize 0#u32) hRev
    let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel PTOP.Satisfier.Native.node c0
    let s0 := H (OpeningFrame5.start 2 semState).address
    let g0 := blockAnswers5 H s0 27 mv.p27
    let k0 := blockAnswers5 H g0.advanced 28 mv.p28
    let b0 := blockAnswers5 H k0.advanced 29 mv.p29
    let b1 := blockAnswers5 H b0.advanced 30 mv.p30
    let qr := queryAnswers5 H b1.advanced mv.p31
    let dModel : PModel.Input := ⟨attempt, mv.foldedInput.payload, mv.foldedInput.salt⟩
    let op := closedOpening6 a5 m5 x H 2 semState attempt ctx saltSeed
    op.first = [g0, k0, b0] ∧
    op.second = some b1 ∧
    op.queries = some qr ∧
    op.tree = foldedEvents6 x H dModel 18 ∧
    op.cut = (match qr.outcome with | .exhausted _ => .queryExhausted | .accepted _ _ => .success) ∧
    op.rho = (match qr.outcome with | .exhausted _ => none | .accepted _ st => some (blockAnswers5 H st 32 [])) := by
  intro a5 c0 mv s0 g0 k0 b0 b1 qr dModel op
  have hp27 : (a5.encode (a5.y1 (a5.columns (restrictMaterial5 m5)) (restrictMaterial5 m5).z1)).1 = mv.p27 :=
    (arith_p27_eq layout pre index variant aw ae m5 columnsModel hcols).trans (mv_p27 ..).symm
  have hq_ext := arith_batch_eq layout pre index variant aw ae m5 columnsModel hcols mv.gammaModel
  have hp28 : (a5.encode (fun _ : Fin 1 => a5.inactive (a5.batch (a5.columns (restrictMaterial5 m5)) mv.gammaModel) (restrictMaterial5 m5))).1 = mv.p28 :=
    (arith_p28_eq layout pre index variant aw ae m5 columnsModel c0
      (issuedTraceRecord_inactive_eq _ _ _ hRev) mv.gammaModel _ hq_ext).trans (mv_p28 ..).symm
  obtain ⟨w, hw_eq, hw_ext⟩ := arith_weights_eq layout pre index variant aw ae haw m5 c0
    (issuedTraceRecord_order_eq _ _ _ hRev) (issuedTraceRecord_first_eq _ _ _ hRev)
    (issuedTraceRecord_inactive_eq _ _ _ hRev) (issuedTraceRecord_shift_eq _ _ _ hRev)
    (issuedTraceRecord_alpha_eq platform hI hRev)
    (issuedTraceRecord_zx_eq platform hI hRev)
    (issuedTraceRecord_zy_eq platform hI hRev) mv.kappaModel
  have hp29 : (a5.encode (a5.round (a5.batch (a5.columns (restrictMaterial5 m5)) mv.gammaModel) w)).1 = mv.p29 :=
    (arith_p29_eq layout pre index variant aw ae columnsModel c0 mv.gammaModel mv.kappaModel _ w
      hq_ext hw_ext).trans (mv_p29 ..).symm
  have hq1_ext := arith_fold_eq layout pre index variant aw ae columnsModel mv.gammaModel mv.alpha0Model _ hq_ext
  have hw1_ext := arith_dual_eq layout pre index variant aw ae c0 mv.kappaModel mv.alpha0Model w hw_ext
  have heval_eq : a5.evaluate (a5.fold (n := 256) (a5.batch (a5.columns (restrictMaterial5 m5)) mv.gammaModel) mv.alpha0Model false) =
      some mv.wordModel := by
    rw [mv_wordModel]
    exact arith_eval_eq layout pre index variant aw ae hae columnsModel mv.gammaModel mv.alpha0Model _ hq1_ext
  have hd_eq : (⟨attempt, fun i => (foldedPayload5 a5 mv.wordModel i).1,
      answerAt ((List.range (2 ^ 18)).map fun i => answer H (saltFrame H ctx saltSeed 0x72 i))⟩ : PModel.Input) =
      dModel := by
    refine congrArg₂ (PModel.Input.mk attempt) (funext fun i => ?_) ?_
    · rw [mv_foldedInput]
      exact arith_foldedPayload5_eq layout pre index variant aw ae H ctx saltSeed mv.wordModel i
    · rw [mv_foldedInput, s8_foldedInput_salt]
  have hroot_eq : foldedRoot6 x H dModel 18 = mv.foldedRoot := by
    rw [mv_foldedRoot]
    unfold foldedRoot6
    have hfi0 : mv.foldedInput = ⟨0, mv.foldedInput.payload, mv.foldedInput.salt⟩ := by
      cases h : mv.foldedInput with
      | mk att pay slt =>
        have hatt : att = 0 := by
          have := congrArg PModel.Input.attempt h
          rw [mv_foldedInput, s8_foldedInput_attempt] at this
          exact this.symm
        subst hatt; rfl
    conv_rhs => rw [hfi0]
    exact congrFun (foldRow_attempt_indep x (foldedHash6 H) attempt 0
      mv.foldedInput.payload mv.foldedInput.salt 18) 0
  have hc1b_eq : (a5.encode (a5.round
      (a5.fold (n := 256) (a5.batch (a5.columns (restrictMaterial5 m5)) mv.gammaModel) mv.alpha0Model false)
      (a5.fold (n := 256) w mv.alpha0Model true))).1 = mv.c1bytesVal :=
    (arith_c1bytes_eq layout pre index variant aw ae columnsModel c0 mv.gammaModel mv.kappaModel mv.alpha0Model
      _ _ hq1_ext hw1_ext).trans (mv_c1bytes ..).symm
  have hp30 : bytes (foldedRoot6 x H dModel 18) ++
      (a5.encode (a5.round
        (a5.fold (n := 256) (a5.batch (a5.columns (restrictMaterial5 m5)) mv.gammaModel) mv.alpha0Model false)
        (a5.fold (n := 256) w mv.alpha0Model true))).1 = mv.p30 := by
    rw [hroot_eq, hc1b_eq, mv_p30]
  have hp31 : (a5.encode (a5.fold (n := 64)
      (a5.fold (n := 256) (a5.batch (a5.columns (restrictMaterial5 m5)) mv.gammaModel) mv.alpha0Model false)
      mv.alpha1Model false)).1 = mv.p31 :=
    (arith_p31_eq layout pre index variant aw ae columnsModel mv.gammaModel mv.alpha0Model mv.alpha1Model
      _ hq1_ext).trans (mv_p31 ..).symm
  exact closedOpening6_steps_eq a5 m5 x H semState attempt ctx saltSeed
    mv.p27 mv.p28 mv.p29 mv.p30 mv.p31
    mv.gammaModel mv.kappaModel mv.alpha0Model mv.alpha1Model
    w mv.wordModel dModel
    hp27 (mv_gamma ..) hp28 (mv_kappa ..) hw_eq hp29 (mv_alpha0 ..)
    heval_eq hd_eq hp30 (mv_alpha1 ..) hp31

/-! ## 4. `foldedEvents6` & `assemble8` Readback Lemmas -/

private theorem findSome?_append_of_right_none {α β : Type} (l1 l2 : List α) (f : α → Option β)
    (h2 : l2.findSome? f = none) : (l1 ++ l2).findSome? f = l1.findSome? f := by
  induction l1 with
  | nil => simp [h2]
  | cons a t ih =>
    simp only [List.cons_append, List.findSome?_cons]
    cases f a with
    | none => exact ih
    | some b => rfl

private theorem findSome?_append_of_left_none {α β : Type} (l1 l2 : List α) (f : α → Option β)
    (h1 : l1.findSome? f = none) : (l1 ++ l2).findSome? f = l2.findSome? f := by
  induction l1 with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, List.findSome?_cons] at h1 ⊢
    cases hfa : f a with
    | none =>
      rw [hfa] at h1
      exact ih h1
    | some b =>
      rw [hfa] at h1; cases h1

private theorem findSome?_eq_none_of_forall {α β : Type} (l : List α) (f : α → Option β)
    (h : ∀ x ∈ l, f x = none) : l.findSome? f = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.findSome?_cons, h a (by simp)]
    exact ih (fun x hx => h x (by simp [hx]))

private theorem findSome?_range_unique {β : Type} (n : Nat) (f : Nat → Option β) (idx : Nat) (b : β)
    (hidx : idx < n) (hat : f idx = some b) (hother : ∀ j, j ≠ idx → f j = none) :
    (List.range n).findSome? f = some b := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ]
    by_cases hlt : idx < m
    · rw [findSome?_append_of_right_none]
      · exact ih hlt
      · simp [hother m (by omega)]
    · have hm : m = idx := by omega
      subst hm
      rw [findSome?_append_of_left_none]
      · simp [hat]
      · apply findSome?_eq_none_of_forall
        intro j hj
        rw [List.mem_range] at hj
        exact hother j (by omega)

private theorem findSome?_flatMap_eq {α β γ : Type} (l : List α) (g : α → List β) (f : β → Option γ) :
    (l.flatMap g).findSome? f = l.findSome? (fun a => (g a).findSome? f) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons, List.findSome?_cons]
    cases h : (g a).findSome? f with
    | none => rw [findSome?_append_of_left_none _ _ _ h, ih]
    | some c =>
      have h2 : ∀ (l1 l2 : List β), l1.findSome? f = some c → (l1 ++ l2).findSome? f = some c := by
        intro l1 l2 h1
        induction l1 with
        | nil => cases h1
        | cons x xs ih1 =>
          simp only [List.cons_append, List.findSome?_cons] at h1 ⊢
          cases hfx : f x with
          | none => rw [hfx] at h1; exact ih1 h1
          | some d => rw [hfx] at h1; exact h1
      exact h2 (g a) (t.flatMap g) h

theorem foldedEvents6_mem_tree_is_folded (x : Public) (H : Hash) (d : PModel.Input) (h : Nat)
    (e : SEvent) (he : e ∈ foldedEvents6 x H d h) :
    (∀ t l v p c o, e = .commit t l v p c o → t = .folded) ∧
    (∀ id t l i le re a b v p c o, e = .buildNode id t l i le re a b v p c o → t = .folded) ∧
    (∀ id t ht j r, e = .treeBuilt id t ht j r → t = .folded) := by
  unfold foldedEvents6 bodyEvents3 PModel.closed at he
  rw [List.mem_map] at he
  obtain ⟨e0, he0, rfl⟩ := he
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at he0
  rcases he0 with (⟨i, _, rfl⟩ | ⟨l, _, i, _, rfl⟩) | rfl
  · simp only [PModel.leafEvent, foldedEvent6]
    exact ⟨fun _ _ _ _ _ _ heq => (by injection heq with ht; exact ht.symm),
      fun _ _ _ _ _ _ _ _ _ _ _ _ heq => (by cases heq),
      fun _ _ _ _ _ heq => (by cases heq)⟩
  · simp only [PModel.nodeEvent, foldedEvent6]
    exact ⟨fun _ _ _ _ _ _ heq => (by cases heq),
      fun _ _ _ _ _ _ _ _ _ _ _ _ heq => (by injection heq with _ ht; exact ht.symm),
      fun _ _ _ _ _ heq => (by cases heq)⟩
  · simp only [foldedEvent6]
    exact ⟨fun _ _ _ _ _ _ heq => (by cases heq),
      fun _ _ _ _ _ _ _ _ _ _ _ _ heq => (by cases heq),
      fun _ _ _ _ _ heq => (by injection heq with _ ht; exact ht.symm)⟩

theorem leafData8_foldedEvents6_ne (x : Public) (H : Hash) (d : PModel.Input) (h : Nat)
    (t : Tree) (ht : t ≠ .folded) (idx : Nat) :
    leafData8 (foldedEvents6 x H d h) t idx = none := by
  apply findSome?_eq_none_of_forall
  intro e he
  cases he_eq : e with
  | commit t' l v p c o =>
    have hf := (foldedEvents6_mem_tree_is_folded x H d h e he).1 t' l v p c o he_eq
    subst hf
    simp [ht]
  | _ => rfl

theorem nodeData8_foldedEvents6_ne (x : Public) (H : Hash) (d : PModel.Input) (h : Nat)
    (t : Tree) (ht : t ≠ .folded) (lvl p : Nat) :
    nodeData8 (foldedEvents6 x H d h) t lvl p = none := by
  cases lvl with
  | zero => simp [nodeData8, leafData8_foldedEvents6_ne x H d h t ht p]
  | succ l =>
    apply findSome?_eq_none_of_forall
    intro e he
    cases he_eq : e with
    | buildNode id t' l' i' le re a b v p' c o =>
      have hf := (foldedEvents6_mem_tree_is_folded x H d h e he).2.1 id t' l' i' le re a b v p' c o he_eq
      subst hf
      simp [ht]
    | _ => rfl

theorem rootData8_findSome_foldedEvents6_ne (x : Public) (H : Hash) (d : PModel.Input) (h : Nat)
    (t : Tree) (ht : t ≠ .folded) :
    (foldedEvents6 x H d h).findSome? (fun e => match e with
      | .treeBuilt _ t' _ _ r => if t = t' then some r else none
      | _ => none) = none := by
  apply findSome?_eq_none_of_forall
  intro e he
  cases he_eq : e with
  | treeBuilt id t' ht' j r =>
    have hf := (foldedEvents6_mem_tree_is_folded x H d h e he).2.2 id t' ht' j r he_eq
    subst hf
    simp [ht]
  | _ => rfl

theorem leafData8_foldedEvents6_folded (x : Public) (H : Hash) (d : PModel.Input) (h i : Nat)
    (hi : i < 2 ^ h) :
    leafData8 (foldedEvents6 x H d h) .folded i =
      some (OpenedLeaf8.mk 0x72 (d.payload i) (d.salt i) (PModel.foldRow x (foldedHash6 H) d 0 i)) := by
  unfold leafData8 foldedEvents6 bodyEvents3 PModel.closed
  rw [List.map_append, List.map_append, List.map_map]
  have h1 : ((List.range (PModel.width h 0)).map (foldedEvent6 ∘ PModel.leafEvent x (foldedHash6 H) d (PModel.foldRow x (foldedHash6 H) d h 0))).findSome?
      (fun e => match e with
        | .commit t' l v _ _ _ => if Tree.folded = t' ∧ i = l.position then some (OpenedLeaf8.mk l.tag l.payload l.salt v) else none
        | _ => none) =
      some (OpenedLeaf8.mk 0x72 (d.payload i) (d.salt i) (PModel.foldRow x (foldedHash6 H) d 0 i)) := by
    rw [List.findSome?_map]
    apply findSome?_range_unique (PModel.width h 0) _ i _ (by simpa [PModel.width] using hi)
    · simp [PModel.leafEvent, foldedEvent6, foldedLeaf6, PModel.leaf, PModel.foldRow]
    · intro j hj
      simp [PModel.leafEvent, foldedEvent6, foldedLeaf6, PModel.leaf, Ne.symm hj]
  have h2 : ∀ {α β : Type} (l1 l2 : List α) (f : α → Option β) (b : β),
      l1.findSome? f = some b → (l1 ++ l2).findSome? f = some b := by
    intro α β l1 l2 f b h1
    induction l1 with
    | nil => cases h1
    | cons a t ih =>
      simp only [List.cons_append, List.findSome?_cons] at h1 ⊢
      cases hfa : f a with
      | none => rw [hfa] at h1; exact ih h1
      | some c => rw [hfa] at h1; exact h1
  rw [List.append_assoc]
  exact h2 _ _ _ _ h1

theorem nodeData8_foldedEvents6_folded (x : Public) (H : Hash) (d : PModel.Input) (h lvl p : Nat)
    (hlvl : lvl < h + 1) (hp : p < 2 ^ (h - lvl)) :
    nodeData8 (foldedEvents6 x H d h) .folded lvl p =
      some (PModel.foldRow x (foldedHash6 H) d lvl p) := by
  cases lvl with
  | zero =>
    unfold nodeData8
    rw [leafData8_foldedEvents6_folded x H d h p (by simpa using hp)]
    rfl
  | succ l =>
    unfold nodeData8 foldedEvents6 bodyEvents3 PModel.closed
    dsimp only
    rw [List.map_append, List.map_append, List.append_assoc]
    rw [findSome?_append_of_left_none]
    · have h2 : ∀ {α β : Type} (l1 l2 : List α) (f : α → Option β) (b : β),
          l1.findSome? f = some b → (l1 ++ l2).findSome? f = some b := by
        intro α β l1 l2 f b h1
        induction l1 with
        | nil => cases h1
        | cons a t ih =>
          simp only [List.cons_append, List.findSome?_cons] at h1 ⊢
          cases hfa : f a with
          | none => rw [hfa] at h1; exact ih h1
          | some c => rw [hfa] at h1; exact h1
      apply h2
      rw [List.findSome?_map, findSome?_flatMap_eq]
      apply findSome?_range_unique h _ l _ (by omega)
      · rw [List.findSome?_map]
        apply findSome?_range_unique (PModel.width h (l + 1)) _ p _ (by simpa [PModel.width] using hp)
        · simp [PModel.nodeEvent, foldedEvent6, PModel.foldRow]
        · intro j hj
          simp [PModel.nodeEvent, foldedEvent6, Ne.symm hj]
      · intro l' hl'
        rw [List.findSome?_map]
        apply findSome?_eq_none_of_forall
        intro j _
        simp [PModel.nodeEvent, foldedEvent6, Ne.symm hl']
    · apply findSome?_eq_none_of_forall
      intro e he
      rw [List.mem_map] at he
      obtain ⟨e0, he0, rfl⟩ := he
      rw [List.mem_map] at he0
      obtain ⟨j, _, rfl⟩ := he0
      simp [PModel.leafEvent, foldedEvent6]

theorem rootData8_foldedEvents6_folded (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    (foldedEvents6 x H d h).findSome? (fun e => match e with
      | .treeBuilt _ t' _ _ r => if Tree.folded = t' then some r else none
      | _ => none) = some (foldedRoot6 x H d h) := by
  unfold foldedEvents6 bodyEvents3 PModel.closed
  rw [List.map_append, findSome?_append_of_left_none]
  · simp [foldedEvent6, foldedRoot6]
  · apply findSome?_eq_none_of_forall
    intro e he
    rw [List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at he0
    rcases he0 with ⟨i, _, rfl⟩ | ⟨l, _, i, _, rfl⟩
    · simp [PModel.leafEvent, foldedEvent6]
    · simp [PModel.nodeEvent, foldedEvent6]

/-- Predicate that a prior event list contains no `.folded` tree events (true for every
Stages 1–7 `privateRun.events`, which only emit `.C1`, `.C2`, and `.ordinary` events). -/
def NoFoldedEvents (es : List SEvent) : Prop :=
  ∀ e ∈ es,
    (∀ l v p c o, e ≠ .commit .folded l v p c o) ∧
    (∀ id l i le re a b v p c o, e ≠ .buildNode id .folded l i le re a b v p c o) ∧
    (∀ id ht j r, e ≠ .treeBuilt id .folded ht j r)

private theorem leafData8_none_of_noFolded (es : List SEvent) (h : NoFoldedEvents es) (i : Nat) :
    leafData8 es .folded i = none := by
  apply findSome?_eq_none_of_forall
  intro e he
  cases he_eq : e with
  | commit t' l v p c o =>
    by_cases ht : Tree.folded = t'
    · subst ht; exact absurd he_eq ((h e he).1 l v p c o)
    · simp [ht]
  | _ => rfl

private theorem nodeData8_none_of_noFolded (es : List SEvent) (h : NoFoldedEvents es) (lvl p : Nat) :
    nodeData8 es .folded lvl p = none := by
  cases lvl with
  | zero => simp [nodeData8, leafData8_none_of_noFolded es h p]
  | succ l =>
    apply findSome?_eq_none_of_forall
    intro e he
    cases he_eq : e with
    | buildNode id t' l' i' le re a b v p' c o =>
      by_cases ht : Tree.folded = t'
      · subst ht; exact absurd he_eq ((h e he).2.1 id l' i' le re a b v p' c o)
      · simp [ht]
    | _ => rfl

private theorem rootData8_folded_append_of_noFolded (es1 es2 : List SEvent) (h : NoFoldedEvents es1) :
    rootData8 (es1 ++ es2) .folded = rootData8 es2 .folded := by
  unfold rootData8
  rw [findSome?_append_of_left_none]
  apply findSome?_eq_none_of_forall
  intro e he
  cases he_eq : e with
  | treeBuilt id t' ht' j r =>
    by_cases ht : Tree.folded = t'
    · subst ht; exact absurd he_eq ((h e he).2.2 id ht' j r)
    · simp [ht]
  | _ => rfl

private theorem rootData8_folded_foldedEvents6 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    rootData8 (foldedEvents6 x H d h) .folded = foldedRoot6 x H d h := by
  unfold rootData8 foldedEvents6 bodyEvents3 PModel.closed
  rw [List.map_append, findSome?_append_of_left_none]
  · simp [foldedEvent6, foldedRoot6]
  · apply findSome?_eq_none_of_forall
    intro e he
    rw [List.mem_map] at he
    obtain ⟨e0, he0, rfl⟩ := he
    simp only [List.mem_append, List.mem_map, List.mem_flatMap] at he0
    rcases he0 with ⟨i, _, rfl⟩ | ⟨l, _, i, _, rfl⟩
    · simp [PModel.leafEvent, foldedEvent6]
    · simp [PModel.nodeEvent, foldedEvent6]

private theorem find?_append_left_of_forall_false {α : Type} (l1 l2 : List α) (p : α → Bool)
    (h1 : ∀ a ∈ l1, p a = false) : (l1 ++ l2).find? p = l2.find? p := by
  induction l1 with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, List.find?_cons, h1 a (by simp)]
    exact ih (fun x hx => h1 x (by simp [hx]))

private theorem find?_append_right_of_forall_false {α : Type} (l1 l2 : List α) (p : α → Bool)
    (h2 : ∀ a ∈ l2, p a = false) : (l1 ++ l2).find? p = l1.find? p := by
  induction l1 with
  | nil =>
    simp only [List.nil_append, List.find?_nil]
    induction l2 with
    | nil => rfl
    | cons a t ih =>
      simp only [List.find?_cons, h2 a (by simp)]
      exact ih (fun x hx => h2 x (by simp [hx]))
  | cons a t ih =>
    simp only [List.cons_append, List.find?_cons]
    cases p a with
    | false => exact ih
    | true => rfl

/-! ## 5. Headline Same-Run Stage 8 Outcome Equality (Zero Free `(ch, es, modelPub)`) -/

/-- **Complete Same-Run Stage 8 Outcome Equality (`prove_from_semantics_eq_closedOpening6_sameRun`)**:
Instantiates `R2LRepairStage8.prove_from_semantics_outcome_eq_emittedNonDeg_final` with:
- the ACTUAL emitted `PTOP.R2L.Asm3.nonDegenerateCheckInst`,
- the concrete `realG := realTemplate Compile.unissuedPublic` and `PTOP.Satisfier.Native.node`,
- the SAME run's `op := closedOpening6 a5 m5 x H 2 semState attempt ctx saltSeed`,
  `o := ⟨r4, some op⟩`, `es := r4.priorCall.privateRun.events ++ op.tree`, and
  `challenges7` / `assemble8 o op ch.queries`.
Discharges ALL 20 `hch_*`, `hes_*`, and `hpub_*` hypotheses unconditionally with ZERO free
variables! -/
theorem prove_from_semantics_eq_closedOpening6_sameRun
    (platform : I1.PlatformWord64)
    (hmap : ArrayMapQueryWords8)
    (R : GuardLibraryRows2)
    (hRevSpec : PTOP.QuickPin3.StdU32ReverseBits)
    (hRev : ReverseBitsTotal)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    {wrap32 : Array U8 32#usize → zeroize.Zeroizing (Array U8 32#usize)}
    (hasref : ZeroizingAsRef32Row wrap32)
    (hres : StdTryReserveExactContents)
    (havail : NativeAllocationSuccess Stage8AllocationRequirements)
    (hactive_masks : ActiveRowMasksReturned)
    (layout : TraceLayoutObligation23 Compile.maskPivot realG
      (PTOP.TraceModelP.elig Compile.maskPivot realG)
      (PTOP.TraceModelP.depR Compile.maskPivot realG))
    (pre : PTOP.EarlyRows.Columns FieldInstance54.QM31 10)
    (index : Nat) (variant : R0P.Variant)
    (aw : OpeningMaterial21 → E5 → Bool) (ae : Vector5 256 → Bool)
    (haw : ∀ m k, aw m k = true) (hae : ∀ q, ae q = true)
    (H : Hash) (x : Public)
    (pub : aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public)
    (built : host_semantic.BuiltSemantics Hash)
    (backend : prover.Backend Hash)
    (reserved : ReservedStateOnlyAttemptSecrets)
    (context : StateOnlyHidingContext)
    (m5 : Material5) (semState : State) (attempt : Nat) (ctx : Context) (saltSeed : State)
    (r4 : Result4) (sc : SumResult4) (circ : CircleResult4)
    (hsc_alpha : sc.cursor.alpha = m5.alpha)
    (hcirc_z0 : circ.z0 = m5.z0)
    (hcirc_z1 : circ.z1 = m5.z1)
    (hr4_rows_lt27 : ∀ z ∈ r4.rows, z.row < 27)
    (hno_fold : NoFoldedEvents r4.priorCall.privateRun.events)
    (columnsModel : Fin 29 → Fin 1024 → E5)
    (hcols : ∀ (l : Fin 29) (j : Fin 1024),
      FieldInstanceVb.ext54 (columnsModel l j) =
        realG.embedding
          ((arithmeticColumns23 Compile.maskPivot realG PTOP.Satisfier.base layout
            PTOP.Satisfier.words PTOP.Satisfier.tower realRep pre index variant
            (restrictOpening21 (restrictMaterial5 m5)).material).1 l (PTOP.TracePhysP.physEquiv j)))
    (hdom : DomainLevelsValues backend.domain PTOP.Satisfier.Native.node)
    (hlow : ColumnsLowOnly columnsModel)
    (hc1_ok : ∀ c, backend.c1 = some c → CommitmentWordsLenOk c)
    (hc2_ok : ∀ c, backend.c2 = some c → CommitmentWordsLenOk c)
    (hI :
      let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
        PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
        PTOP.Satisfier.Native.node aw ae)
      let op := closedOpening6 a5 m5 x H 2 semState attempt ctx saltSeed
      Stage7To8Values wrap32 built backend reserved context m5 semState ctx saltSeed
        ⟨r4, some op⟩ columnsModel)
    (hhigh :
      let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
        PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
        PTOP.Satisfier.Native.node aw ae)
      let op := closedOpening6 a5 m5 x H 2 semState attempt ctx saltSeed
      SemanticRowsHighZero (priorRecords ⟨r4, some op⟩)) :
    let a5 := liftArith521 (arithmetic523 Compile.maskPivot realG PTOP.Satisfier.base layout
      PTOP.Satisfier.words PTOP.Satisfier.tower realRep PTOP.Satisfier.ext pre index variant
      PTOP.Satisfier.Native.node aw ae)
    let op := closedOpening6 a5 m5 x H 2 semState attempt ctx saltSeed
    let o : Result6 := ⟨r4, some op⟩
    prover.prove_from_semantics oracleDigest PTOP.R2L.Asm3.nonDegenerateCheckInst pub .S2 H backend built
      (reserved, context) () =
      match op.cut with
      | .queryExhausted => ok (.Err verifier.Error.Rejected, ())
      | .success =>
          match challenges7 m5.material.semantic sc circ op with
          | none => ok (.Err verifier.Error.Rejected, ())
          | some ch =>
              if !(realModelTraceGuard ch) then ok (.Err verifier.Error.Rejected, ())
              else if !(realModelGuard4 ch) then ok (.Err verifier.Error.Rejected, ())
              else if realModelNonDegenerateCheck ch then ok (.Ok (compactPayload (assemble8 o op ch.queries)).1, ())
              else ok (.Err verifier.Error.Rejected, ())
      | _ => ok (.Err verifier.Error.Rejected, ()) := by
  intro a5 op o
  let c0 := issuedTraceRecord realG built.alpha built.z (Array.repeat 22#usize 0#u32) hRev
  let mv := mkStage8ModelValues H x semState ctx saltSeed m5 columnsModel PTOP.Satisfier.Native.node c0
  let s0 := H (OpeningFrame5.start 2 semState).address
  let g0 := blockAnswers5 H s0 27 mv.p27
  let k0 := blockAnswers5 H g0.advanced 28 mv.p28
  let b0 := blockAnswers5 H k0.advanced 29 mv.p29
  let b1 := blockAnswers5 H b0.advanced 30 mv.p30
  let qr := queryAnswers5 H b1.advanced mv.p31
  let dModel : PModel.Input := ⟨attempt, mv.foldedInput.payload, mv.foldedInput.salt⟩
  obtain ⟨hop_first, hop_second, hop_queries, hop_tree, hop_cut, hop_rho⟩ :=
    mkStage8ModelValues_eq_closedOpening6 platform hRev layout pre index variant aw ae haw hae
      H x m5 semState attempt ctx saltSeed o columnsModel hI hcols
  -- Build concrete `ch0 : PublicChallenges7` for THIS run
  let rhoBlock : Block5 :=
    match qr.outcome with
    | .exhausted _ => blockAnswers5 H b1.advanced 32 []
    | .accepted _ st => blockAnswers5 H st 32 []
  let ch0 : PublicChallenges7 :=
    ⟨m5.material.semantic.lambda, m5.material.semantic.chi, m5.material.semantic.later,
     m5.alpha, m5.z0, m5.z1,
     mv.gammaModel, mv.kappaModel, mv.alpha0Model, mv.alpha1Model,
     qr.outcome.positions, Semantic.sample rhoBlock.squeezed⟩
  let es := o.priorResult.priorCall.privateRun.events ++ op.tree
  let modelPub := assemble8 o op ch0.queries
  have hprior_lt27 : ∀ rec ∈ priorRecords o, rec.row < 27 := by
    intro rec hrec
    unfold priorRecords at hrec
    rw [List.mem_append] at hrec
    rcases hrec with h14 | hsem
    · rw [List.mem_filterMap] at h14
      obtain ⟨e, _, he⟩ := h14
      cases e with
      | ordinary ord =>
        cases ord with
        | query q' _ _ _ _ =>
          cases q' with
          | semantic _ r _ p =>
            dsimp only at he
            split_ifs at he with hr
            injection he with hrec_eq
            rw [← hrec_eq, hr]; dsimp only; omega
          | _ => simp at he
        | _ => simp at he
      | _ => simp at he
    · rw [List.mem_map] at hsem
      obtain ⟨z, hz, rfl⟩ := hsem
      exact hr4_rows_lt27 z hz
  have hrecords_eq : modelPub.records =
      priorRecords o ++
        [PublishedRecord8.mk 27 mv.p27, PublishedRecord8.mk 28 mv.p28,
         PublishedRecord8.mk 29 mv.p29, PublishedRecord8.mk 30 mv.p30,
         PublishedRecord8.mk 31 mv.p31] := by
    unfold modelPub assemble8 priorRecords
    dsimp only
    rw [hop_first, hop_second, hop_queries]
    simp only [List.map_cons, List.map_nil, Option.toList_some, List.cons_append, List.nil_append,
      blockAnswers5_row, blockAnswers5_payload, queryAnswers5_payload, List.append_assoc]
    rfl
  have hmain := prove_from_semantics_outcome_eq_emittedNonDeg_final
    platform hmap R hRevSpec hRev anyR pairEq hasref hres havail hactive_masks
    H x pub built backend reserved context m5 semState ctx saltSeed o columnsModel hI
    PTOP.Satisfier.Native.node hdom hhigh hlow hc1_ok hc2_ok
    realG realG_inactive realG_shift realG_node Compile.nativeFoldPoint
    ch0 rfl rfl rfl rfl rfl rfl rfl rfl
    es
    (fun idx => findSome?_append_of_right_none _ _ _
      (by rw [hop_tree]; exact leafData8_foldedEvents6_ne x H dModel 18 .C1 (by decide) idx))
    (fun d p => by
      cases d with
      | zero =>
        simp only [nodeData8]
        exact congrArg (Option.map OpenedLeaf8.digest)
          (findSome?_append_of_right_none _ _ _
            (by rw [hop_tree]; exact leafData8_foldedEvents6_ne x H dModel 18 .C1 (by decide) p))
      | succ l =>
        exact findSome?_append_of_right_none _ _ _
          (by rw [hop_tree]; exact nodeData8_foldedEvents6_ne x H dModel 18 .C1 (by decide) (l + 1) p))
    (fun idx => findSome?_append_of_right_none _ _ _
      (by rw [hop_tree]; exact leafData8_foldedEvents6_ne x H dModel 18 .C2 (by decide) idx))
    (fun d p => by
      cases d with
      | zero =>
        simp only [nodeData8]
        exact congrArg (Option.map OpenedLeaf8.digest)
          (findSome?_append_of_right_none _ _ _
            (by rw [hop_tree]; exact leafData8_foldedEvents6_ne x H dModel 18 .C2 (by decide) p))
      | succ l =>
        exact findSome?_append_of_right_none _ _ _
          (by rw [hop_tree]; exact nodeData8_foldedEvents6_ne x H dModel 18 .C2 (by decide) (l + 1) p))
    (fun v hv => by
      dsimp only
      have hl : leafData8 es .folded v =
          some ⟨0x72, dModel.payload v, dModel.salt v, PModel.foldRow x (foldedHash6 H) dModel 0 v⟩ := by
        unfold leafData8
        rw [findSome?_append_of_left_none _ _ _ (leafData8_none_of_noFolded _ hno_fold v), hop_tree]
        exact leafData8_foldedEvents6_folded x H dModel 18 v (by omega)
      rw [hl]
      change _ = mv.foldedInput.payload v
      rw [mv_foldedInput]
      exact (s8_foldedInput_payload_lt H ctx saltSeed mv.wordModel v hv).symm)
    (fun v hv => by
      dsimp only
      have hl : leafData8 es .folded v =
          some ⟨0x72, dModel.payload v, dModel.salt v, PModel.foldRow x (foldedHash6 H) dModel 0 v⟩ := by
        unfold leafData8
        rw [findSome?_append_of_left_none _ _ _ (leafData8_none_of_noFolded _ hno_fold v), hop_tree]
        exact leafData8_foldedEvents6_folded x H dModel 18 v (by omega)
      rw [hl]; rfl)
    (fun d hd p hp => by
      dsimp only
      have hn : nodeData8 es .folded d p = some (PModel.foldRow x (foldedHash6 H) dModel d p) := by
        cases d with
        | zero =>
          simp only [nodeData8]
          have hl : leafData8 es .folded p =
              some ⟨0x72, dModel.payload p, dModel.salt p, PModel.foldRow x (foldedHash6 H) dModel 0 p⟩ := by
            unfold leafData8
            rw [findSome?_append_of_left_none _ _ _ (leafData8_none_of_noFolded _ hno_fold p), hop_tree]
            exact leafData8_foldedEvents6_folded x H dModel 18 p (by simpa using hp)
          rw [hl]; rfl
        | succ l =>
          unfold nodeData8
          dsimp only [es]
          rw [findSome?_append_of_left_none _ _ _ (nodeData8_none_of_noFolded _ hno_fold (l + 1) p), hop_tree]
          exact nodeData8_foldedEvents6_folded x H dModel 18 (l + 1) p hd hp
      rw [hn, Option.getD_some]
      have hfi0 : mv.foldedInput = ⟨0, mv.foldedInput.payload, mv.foldedInput.salt⟩ := by
        cases h : mv.foldedInput with
        | mk att pay slt =>
          have hatt : att = 0 := by
            have := congrArg PModel.Input.attempt h
            rw [mv_foldedInput, s8_foldedInput_attempt] at this
            exact this.symm
          subst hatt; rfl
      conv_lhs => rw [hfi0]
      exact congrFun (foldRow_attempt_indep x (foldedHash6 H) 0 attempt
        mv.foldedInput.payload mv.foldedInput.salt d) p)
    modelPub
    (by
      dsimp only
      change (rootData8 es .C1, rootData8 es .C2, rootData8 es .folded) = _
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · unfold rootData8
        dsimp only [es]
        rw [findSome?_append_of_right_none _ _ _
          (by rw [hop_tree]; exact rootData8_findSome_foldedEvents6_ne x H dModel 18 .C1 (by decide))]
      · unfold rootData8
        dsimp only [es]
        rw [findSome?_append_of_right_none _ _ _
          (by rw [hop_tree]; exact rootData8_findSome_foldedEvents6_ne x H dModel 18 .C2 (by decide))]
      · dsimp only [es, o]
        rw [rootData8_folded_append_of_noFolded _ _ hno_fold, hop_tree,
          rootData8_folded_foldedEvents6, mv_foldedRoot]
        unfold foldedRoot6
        have hfi0 : mv.foldedInput = ⟨0, mv.foldedInput.payload, mv.foldedInput.salt⟩ := by
          cases h : mv.foldedInput with
          | mk att pay slt =>
            have hatt : att = 0 := by
              have := congrArg PModel.Input.attempt h
              rw [mv_foldedInput, s8_foldedInput_attempt] at this
              exact this.symm
            subst hatt; rfl
        conv_rhs => rw [hfi0]
        exact congrFun (foldRow_attempt_indep x (foldedHash6 H) attempt 0
          mv.foldedInput.payload mv.foldedInput.salt 18) 0)
    (fun r hr => by
      unfold recordPayload
      rw [hrecords_eq, find?_append_right_of_forall_false]
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega)
    (by
      unfold recordPayload
      rw [hrecords_eq, find?_append_left_of_forall_false]
      · rfl
      · intro a ha; have := hprior_lt27 a ha; simp; omega)
    (by
      unfold recordPayload
      rw [hrecords_eq, find?_append_left_of_forall_false]
      · rfl
      · intro a ha; have := hprior_lt27 a ha; simp; omega)
    (by
      unfold recordPayload
      rw [hrecords_eq, find?_append_left_of_forall_false]
      · rfl
      · intro a ha; have := hprior_lt27 a ha; simp; omega)
    (by
      unfold recordPayload
      rw [hrecords_eq, find?_append_left_of_forall_false]
      · rfl
      · intro a ha; have := hprior_lt27 a ha; simp; omega)
    (by
      unfold recordPayload
      rw [hrecords_eq, find?_append_left_of_forall_false]
      · rfl
      · intro a ha; have := hprior_lt27 a ha; simp; omega)
    rfl
    rfl
  dsimp only at hmain
  rw [hmain]
  cases hqr : qr.outcome with
  | exhausted _ =>
    rw [hop_cut, hqr]
  | accepted _ st =>
    rw [hop_cut, hqr]
    have hch7 : challenges7 m5.material.semantic sc circ op = some ch0 := by
      unfold challenges7
      rw [hop_first, hop_second, hop_queries, hop_rho, hqr]
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.pure_def]
      dsimp only [Bind.bind, Option.bind, ch0, rhoBlock, g0, k0, b0, b1, qr]
      rw [hsc_alpha, hcirc_z0, hcirc_z1, mv_gamma, mv_kappa, mv_alpha0, mv_alpha1, hqr]
    have htg : decide (PTOP.GuardModel.traceGuard (PTOP.GuardModel.sourceIssued realG s8Rep54 FieldInstanceVb.ext54
        PTOP.Satisfier.Native.queryPoint Compile.nativeFoldPoint ch0)) = realModelTraceGuard ch0 := by
      unfold realModelTraceGuard
      rw [sourceIssued_eq_realIssued]
    have hg4 : decide (PTOP.GuardModel.guard4Fixed (PTOP.GuardModel.sourceIssued realG s8Rep54 FieldInstanceVb.ext54
        PTOP.Satisfier.Native.queryPoint Compile.nativeFoldPoint ch0)) = realModelGuard4 ch0 := by
      unfold realModelGuard4
      rw [sourceIssued_eq_realIssued]
    have hnd : decide (PTOP.GuardModel.NonDegenerate (PTOP.GuardModel.sourceIssued realG s8Rep54 FieldInstanceVb.ext54
        PTOP.Satisfier.Native.queryPoint Compile.nativeFoldPoint ch0)) = realModelNonDegenerateCheck ch0 := by
      unfold realModelNonDegenerateCheck
      rw [sourceIssued_eq_realIssued]
    rw [hch7, htg, hg4, hnd]

#print axioms mkStage8ModelValues_eq_closedOpening6
#print axioms leafData8_foldedEvents6_folded
#print axioms nodeData8_foldedEvents6_folded
#print axioms rootData8_foldedEvents6_folded
#print axioms prove_from_semantics_eq_closedOpening6_sameRun

end PTOP.R2L.Repair
end
