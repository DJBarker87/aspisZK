import PlatformWord
import CpAlignModelSemHelpers

/-!
# CpAlign Stages 18–23 Model-to-Model Helpers (`CpAlignModelOpenHelpers`)

Focused, standalone helpers for `CpAlignModelOpen`:
1. `encodeE23_eq_encodeWide_seq`, `encodeE23_eq_encodeLow_seq`, `encodeE23_single_eq_encodeWide`.
2. `functionals_0_eq`, `row27_payload_eq_encodeY1`, `row28_payload_eq_encodeInactive`.
3. Opening transcript steps for rows `27, 28, 29, 30, 31, 32` (`row27_step_eq_chalAt` .. `row32_step_eq_chalAt`)
   using `chalAt_eq_samp` and `stateOf_prefix_eq` (zero concrete `prefixOf` unfolding!).
4. Row-31 query list alignment (`queries_of_row31_accepted`).
-/

set_option autoImplicit false

noncomputable section
namespace CpAlign

open scoped BigOperators
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired
open AspisR1 hiding childIndex
open AspisR1.SemanticCoefficientCodec AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisRefine AspisRefine.CompleteV2 AspisRefine.NonVacuityW12
open AspisRefine.HonestTranscriptW5 AspisRefine.HonestFinalRowsW5 AspisRefine.HonestFrontW5
open AspisRefine.HonestFrontCausalW13 AspisRefine.HonestCausalProgsW17
open AspisRefine.HonestConcreteCompleteW17 AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32
open AspisRefine.HonestFieldsW5 AspisRefine.HonestExplicitAcceptW17
open AspisRefine.OpeningRustW12 AspisRefine.HonestOpeningCausalW13
open AspisRefine.HonestOpeningCausalW14 AspisRefine.HonestOpeningClaims
open AspisRefine.HonestOpeningRows AspisRefine.HonestOpeningFolds
open AspisRefine.HonestWordPacking AspisRefine.HonestStoredRoots
open AspisRefine.NodeMerkleW14 AspisRefine.PayloadW10 AspisRefine.IdentifyW6
open AspisRefine.ComposeW8
open PVSim PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal PVSim.ConsumerBridge
open PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ProtocolRecords
open PTOP.TraceModelP PTOP.TracePhysP PTOP.ComposeArithmetic23P
open PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend ManySpend.Quick
open CpLink CpTrace

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

private theorem pvG_embedding_eq : pvG.embedding = Native.embedding := rfl

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  pvG Native.domain NonVacuityW12.honestTrace honestReg extraCoefficients
  PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
  baseRuleCausal prefixOf HonestOpeningClaims.lowDot

/-! ## 1. `encodeE23` Byte Encoding Helpers -/

theorem encodeE23_eq_encodeWide_seq {n : Nat}
    (v : Fin n → E5) (ws : Fin n → WideExact)
    (hv : ∀ i : Fin n, v i = PTOP.Satisfier.ext.symm (wideEquiv.symm (ws i))) :
    (encodeE23 v).1 = SelectedFieldSequenceCodec.encodeWide ws := by
  unfold encodeE23 SelectedFieldSequenceCodec.encodeWide FixedWidthDecoder.encode
  rw [List.ofFn_eq_map, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [hv i]
  exact rawE23_eq_encodeWide (ws i)

theorem encodeE23_eq_encodeLow_seq {n : Nat}
    (v : Fin n → E5) (ws : Fin n → LowWide)
    (hv : ∀ i : Fin n, v i = PTOP.Satisfier.ext.symm (wideEquiv.symm (ws i).val)) :
    (encodeE23 v).1 = SelectedFieldSequenceCodec.encodeLow ws := by
  unfold encodeE23 SelectedFieldSequenceCodec.encodeLow FixedWidthDecoder.encode
  rw [List.ofFn_eq_map, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [hv i]
  exact rawE23_eq_encodeWide (ws i).val

theorem encodeE23_single_eq_encodeWide (w : WideExact) :
    (encodeE23 (fun _ : Fin 1 => PTOP.Satisfier.ext.symm (wideEquiv.symm w))).1 =
      FoldedLeafCodec.encodeWide w := by
  unfold encodeE23
  simp only [List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil]
  exact rawE23_eq_encodeWide w

/-! ## 2. Rows 27 & 28 Payload Alignment (`y1`, `inactive`) -/

private theorem vec7_0 {α : Type} (v0 v1 v2 v3 v4 v5 v6 : α) : ![v0, v1, v2, v3, v4, v5, v6] 0 = v0 := rfl

theorem functionals_0_eq (alpha : Fin 10 → PTOP.Satisfier.F) (zx zy : Fin 2 → PTOP.Satisfier.F) :
    PTOP.LateRowsPivot.functionals pvG.order pvG.first modelPivot pvG.inactive alpha pvG.shift zx zy 0 =
      PTOP.LateRowsPivot.inactiveLAt modelPivot pvG.inactive := by
  unfold PTOP.LateRowsPivot.functionals; exact vec7_0 ..

private theorem coefficient_apply_open (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool))
    (col : Column PTOP.Satisfier.F 10) (i : Fin 1024) :
    PTOP.LateRowsPivot.coefficient ord col i = col (ord i) := rfl

/-- Exact 928-byte alignment for row 27 (`y1` = `HonestOpeningClaims.row27`). -/
theorem row27_payload_eq_encodeY1
    (m : HonestOpeningClaims.Coeffs) (C_pv : Columns PTOP.Satisfier.F 10)
    (hm : ∀ (l : Fin 29) (i : Fin 1024),
      wideEquiv.symm (m l i).val =
        Native.embedding (PTOP.LateRowsPivot.coefficient pvG.order (C_pv l) i))
    (cs : List LowWide) (z0 z1 : WideExact)
    (alpha : Fin 10 → PTOP.Satisfier.F) (zx zy : Fin 2 → PTOP.Satisfier.F)
    (halpha : ∀ k : Fin 10,
      SelectedOpeningFunctionals.alpha (cs.map Subtype.val) k = wideEquiv (Native.embedding (alpha k)))
    (hz0x : (HonestOpeningRows.circles z0 z1 0).val.1 = wideEquiv (Native.embedding (zx 0)))
    (hz0y : (HonestOpeningRows.circles z0 z1 0).val.2 = wideEquiv (Native.embedding (zy 0)))
    (hz1x : (HonestOpeningRows.circles z0 z1 1).val.1 = wideEquiv (Native.embedding (zx 1)))
    (hz1y : (HonestOpeningRows.circles z0 z1 1).val.2 = wideEquiv (Native.embedding (zy 1)))
    (pt1 : Circle4)
    (hpt1x : MRep pt1.1 = zx 1) (hpt1y : MRep pt1.2 = zy 1) :
    (encodeE23 (fun l : Fin 29 =>
      PTOP.Satisfier.ext.symm (pvG.embedding
        (PTOP.LateRowsPivot.circleL (MRep pt1.1) (MRep pt1.2)
          (PTOP.LateRowsPivot.coefficient pvG.order (C_pv l)))))).1 =
    SelectedFieldSequenceCodec.encodeLow
      (HonestOpeningClaims.row27 m (HonestOpeningRows.rows cs z0 z1)) := by
  apply encodeE23_eq_encodeLow_seq
  intro l
  rw [hpt1x, hpt1y]
  congr 1
  have hval : (HonestOpeningClaims.row27 m (HonestOpeningRows.rows cs z0 z1) l).val =
      wideEquiv (Native.embedding (PTOP.LateRowsPivot.circleL (zx 1) (zy 1)
        (PTOP.LateRowsPivot.coefficient pvG.order (C_pv l)))) := by
    have hdot_def : (HonestOpeningClaims.row27 m (HonestOpeningRows.rows cs z0 z1) l).val =
        ∑ i : Fin 1024, (m l i).val * (HonestOpeningRows.rows cs z0 z1 6 i).val := by
      unfold HonestOpeningClaims.row27 HonestOpeningClaims.value
      exact lowDot_val _ _
    rw [hdot_def]
    have hdot := sum_coeff_mul_rawVector pvG.order
      ((PTOP.LateRowsPivot.circleL (zx 1) (zy 1)).comp
        (PTOP.LateRowsPivot.coefficient pvG.order).toLinearMap) (C_pv l)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hdot
    rw [← hdot, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [honestOpeningRows_eq_rawVector cs z0 z1 alpha zx zy halpha hz0x hz0y hz1x hz1y 6 i,
      functionals_6_eq alpha zx zy, map_mul, map_mul]
    refine congrArg₂ HMul.hMul ?_ rfl
    apply wideEquiv.symm.injective
    rw [RingEquiv.symm_apply_apply]
    exact hm l i
  rw [hval, RingEquiv.symm_apply_apply, pvG_embedding_eq]
  rfl

theorem row28_val (m : HonestOpeningClaims.Coeffs) (r : HonestOpeningClaims.Rows) (gamma : WideExact) :
    (HonestOpeningClaims.row28 m r gamma : WideExact) =
      ∑ j : Fin 1024, HonestOpeningClaims.batch m gamma j * (r 0 j).val := by
  change HonestOpeningClaims.F0 r (HonestOpeningClaims.batch m gamma) = _
  unfold HonestOpeningClaims.F0 AspisR1.RawFunctionalWeights.rawBaseFunctional
    AspisR1.RawFunctionalWeights.rowMap HonestOpeningClaims.raw
  simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]

/-- Exact 32-byte alignment for row 28 (`inactive` = `HonestOpeningClaims.row28`). -/
theorem row28_payload_eq_encodeInactive
    (m : HonestOpeningClaims.Coeffs)
    (cs : List LowWide) (z0 z1 : WideExact)
    (alpha : Fin 10 → PTOP.Satisfier.F) (zx zy : Fin 2 → PTOP.Satisfier.F)
    (halpha : ∀ k : Fin 10,
      SelectedOpeningFunctionals.alpha (cs.map Subtype.val) k = wideEquiv (Native.embedding (alpha k)))
    (hz0x : (HonestOpeningRows.circles z0 z1 0).val.1 = wideEquiv (Native.embedding (zx 0)))
    (hz0y : (HonestOpeningRows.circles z0 z1 0).val.2 = wideEquiv (Native.embedding (zy 0)))
    (hz1x : (HonestOpeningRows.circles z0 z1 1).val.1 = wideEquiv (Native.embedding (zx 1)))
    (hz1y : (HonestOpeningRows.circles z0 z1 1).val.2 = wideEquiv (Native.embedding (zy 1)))
    (gamma : WideExact) (qPV : Vector5 1024)
    (hq : ∀ j : Fin 1024, PTOP.Satisfier.ext (qPV j) = wideEquiv.symm (HonestOpeningClaims.batch m gamma j)) :
    (encodeE23 (fun _ : Fin 1 =>
      PTOP.Satisfier.ext.symm (∑ j : Fin 1024, PTOP.Satisfier.ext (qPV j) *
        pvG.embedding (PTOP.LateRowsPivot.rawVector pvG.order
          (PTOP.LateRowsPivot.inactiveLAt modelPivot pvG.inactive) j)))).1 =
    FoldedLeafCodec.encodeWide
      (HonestOpeningClaims.row28 m (HonestOpeningRows.rows cs z0 z1) gamma) := by
  have hval : (∑ j : Fin 1024, PTOP.Satisfier.ext (qPV j) *
      pvG.embedding (PTOP.LateRowsPivot.rawVector pvG.order
        (PTOP.LateRowsPivot.inactiveLAt modelPivot pvG.inactive) j)) =
      wideEquiv.symm (HonestOpeningClaims.row28 m (HonestOpeningRows.rows cs z0 z1) gamma) := by
    rw [row28_val, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, hq j]
    refine congrArg (wideEquiv.symm (HonestOpeningClaims.batch m gamma j) * ·) ?_
    have h0 := honestOpeningRows_eq_rawVector cs z0 z1 alpha zx zy halpha hz0x hz0y hz1x hz1y 0 j
    rw [functionals_0_eq alpha zx zy] at h0
    rw [h0, RingEquiv.symm_apply_apply, pvG_embedding_eq]
    rfl
  rw [hval]
  exact encodeE23_single_eq_encodeWide _

/-! ## 3. Opening Rows `27..32` Transcript Step Lemmas (Zero `prefixOf` Unfolding) -/

theorem row27_step_eq_chalAt
    (pub : AspisRR.Public) (H : Bytes → State)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (st : State)
    (hst : st = (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 26).2)
    (payload : Bytes)
    (hpay : payload = SelectedFieldSequenceCodec.encodeLow
      ((openRule (prefixOf [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 27)).row27)) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let b := blockAnswers5 H st 27 payload
    b.advanced = (chalAt [] H pub B 27).2 ∧
    gammaSample5 b.squeezed = e5OfWideExact (chalVal (chalAt [] H pub B 27)) := by
  dsimp only
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  have hst' : st = UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (prefixOf [] H pub B 27)) := by
    rw [hst, ← stateOf_prefix_eq H pub B 26 27 rfl]
  have hmsg : msgAt [] H pub B 27 =
      .payload (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 27)).row27) := by
    change rowMsg [] B 27 (prefixOf [] H pub B 27) = _
    unfold rowMsg
    rw [ite_eq_right (by omega)]
    exact baseC_27 semRule r0 c1w c2Rule openRule vRule (prefixOf [] H pub B 27)
  have herase : LiteralTranscript.erase (msgAt [] H pub B 27) =
      .payload (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 27)).row27) := by
    rw [hmsg]; rfl
  have hrep : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub st 27 payload)).2.1 =
      chalAt [] H pub B 27 := by
    rw [hst', hpay, chalAt_eq_samp H pub B 27]
    exact plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H (prefixOf [] H pub B 27)
      27 (by omega) (by omega) (by omega) (by omega)
      (msgAt [] H pub B 27) (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 27)).row27)
      herase _ (openRow_frame_bytes .gamma (openRule (prefixOf [] H pub B 27)).row27)
  have hstep := plainOpenRow_step_eq pub H st 27 payload
  dsimp only at hstep
  rw [hrep] at hstep
  exact ⟨hstep.1, hstep.2.1 rfl⟩

theorem row28_step_eq_chalAt
    (pub : AspisRR.Public) (H : Bytes → State)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (st : State)
    (hst : st = (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 27).2)
    (payload : Bytes)
    (hpay : payload = FoldedLeafCodec.encodeWide
      ((openRule (prefixOf [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 28)).row28)) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let b := blockAnswers5 H st 28 payload
    b.advanced = (chalAt [] H pub B 28).2 ∧
    ordinarySample5 b.squeezed = e5OfWideExact (chalVal (chalAt [] H pub B 28)) := by
  dsimp only
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  have hst' : st = UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (prefixOf [] H pub B 28)) := by
    rw [hst, ← stateOf_prefix_eq H pub B 27 28 rfl]
  have hmsg : msgAt [] H pub B 28 =
      .payload (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 28)).row28) := by
    change rowMsg [] B 28 (prefixOf [] H pub B 28) = _
    unfold rowMsg
    rw [ite_eq_right (by omega)]
    exact baseC_28 semRule r0 c1w c2Rule openRule vRule (prefixOf [] H pub B 28)
  have herase : LiteralTranscript.erase (msgAt [] H pub B 28) =
      .payload (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 28)).row28) := by
    rw [hmsg]; rfl
  have hrep : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub st 28 payload)).2.1 =
      chalAt [] H pub B 28 := by
    rw [hst', hpay, chalAt_eq_samp H pub B 28]
    exact plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H (prefixOf [] H pub B 28)
      28 (by omega) (by omega) (by omega) (by omega)
      (msgAt [] H pub B 28) (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 28)).row28)
      herase _ (openRow_frame_bytes .kappa (openRule (prefixOf [] H pub B 28)).row28)
  have hstep := plainOpenRow_step_eq pub H st 28 payload
  dsimp only at hstep
  rw [hrep] at hstep
  exact ⟨hstep.1, hstep.2.2.1 (Or.inl rfl)⟩

theorem row29_step_eq_chalAt
    (pub : AspisRR.Public) (H : Bytes → State)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (st : State)
    (hst : st = (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 28).2)
    (payload : Bytes)
    (hpay : payload = SelectedFieldSequenceCodec.encodeWide
      ((openRule (prefixOf [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 29)).row29)) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let b := blockAnswers5 H st 29 payload
    b.advanced = (chalAt [] H pub B 29).2 ∧
    ordinarySample5 b.squeezed = e5OfWideExact (chalVal (chalAt [] H pub B 29)) := by
  dsimp only
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  have hst' : st = UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (prefixOf [] H pub B 29)) := by
    rw [hst, ← stateOf_prefix_eq H pub B 28 29 rfl]
  have hmsg : msgAt [] H pub B 29 =
      .payload (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 29)).row29) := by
    change rowMsg [] B 29 (prefixOf [] H pub B 29) = _
    unfold rowMsg
    rw [ite_eq_right (by omega)]
    exact baseC_29 semRule r0 c1w c2Rule openRule vRule (prefixOf [] H pub B 29)
  have herase : LiteralTranscript.erase (msgAt [] H pub B 29) =
      .payload (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 29)).row29) := by
    rw [hmsg]; rfl
  have hrep : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub st 29 payload)).2.1 =
      chalAt [] H pub B 29 := by
    rw [hst', hpay, chalAt_eq_samp H pub B 29]
    exact plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H (prefixOf [] H pub B 29)
      29 (by omega) (by omega) (by omega) (by omega)
      (msgAt [] H pub B 29) (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 29)).row29)
      herase _ (openRow_frame_bytes .first (openRule (prefixOf [] H pub B 29)).row29)
  have hstep := plainOpenRow_step_eq pub H st 29 payload
  dsimp only at hstep
  rw [hrep] at hstep
  exact ⟨hstep.1, hstep.2.2.1 (Or.inr (Or.inl rfl))⟩

theorem row30_step_eq_chalAt
    (pub : AspisRR.Public) (H : Bytes → State)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (st : State)
    (hst : st = (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 29).2)
    (payload : Bytes)
    (hpay : payload = OpeningRecordCodec.stateBytes ((openRule (prefixOf [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 30)).row30.1) ++
      SelectedFieldSequenceCodec.encodeWide
        ((openRule (prefixOf [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 30)).row30.2)) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let b := blockAnswers5 H st 30 payload
    b.advanced = (chalAt [] H pub B 30).2 ∧
    ordinarySample5 b.squeezed = e5OfWideExact (chalVal (chalAt [] H pub B 30)) := by
  dsimp only
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  have hst' : st = UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (prefixOf [] H pub B 30)) := by
    rw [hst, ← stateOf_prefix_eq H pub B 29 30 rfl]
  have hmsg : msgAt [] H pub B 30 =
      .second (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 30)).row30)
        (vRule (prefixOf [] H pub B 30)) := by
    change rowMsg [] B 30 (prefixOf [] H pub B 30) = _
    unfold rowMsg
    rw [ite_eq_right (by omega)]
    exact baseC_30 semRule r0 c1w c2Rule openRule vRule (prefixOf [] H pub B 30)
  have herase : LiteralTranscript.erase (msgAt [] H pub B 30) =
      .payload (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 30)).row30) := by
    rw [hmsg]; rfl
  have hrep : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub st 30 payload)).2.1 =
      chalAt [] H pub B 30 := by
    rw [hst', hpay, chalAt_eq_samp H pub B 30]
    exact plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H (prefixOf [] H pub B 30)
      30 (by omega) (by omega) (by omega) (by omega)
      (msgAt [] H pub B 30) (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 30)).row30)
      herase _ (openRow_frame_bytes .second (openRule (prefixOf [] H pub B 30)).row30)
  have hstep := plainOpenRow_step_eq pub H st 30 payload
  dsimp only at hstep
  rw [hrep] at hstep
  exact ⟨hstep.1, hstep.2.2.1 (Or.inr (Or.inr rfl))⟩

theorem row31_step_eq_chalAt
    (pub : AspisRR.Public) (H : Bytes → State)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (st : State)
    (hst : st = (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 30).2)
    (payload : Bytes)
    (hpay : payload = SelectedFieldSequenceCodec.encodeWide
      ((openRule (prefixOf [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 31)).row31))
    (qs : List Nat) (s32 : State)
    (hacc : (queryAnswers5 H st payload).outcome = .accepted qs s32) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    chalAt [] H pub B 31 = UnifiedSampler.liftQuery (.ok qs, s32) ∧
    ¬ CompleteV2Row8.Row31Refused (chalAt [] H pub B 31).1 ∧
    (chalAt [] H pub B 31).2 = s32 := by
  dsimp only
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  have hst' : st = UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (prefixOf [] H pub B 31)) := by
    rw [hst, ← stateOf_prefix_eq H pub B 30 31 rfl]
  have hmsg : msgAt [] H pub B 31 =
      .payload (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 31)).row31) := by
    change rowMsg [] B 31 (prefixOf [] H pub B 31) = _
    unfold rowMsg
    rw [ite_eq_right (by omega)]
    exact baseC_31 semRule r0 c1w c2Rule openRule vRule (prefixOf [] H pub B 31)
  have herase : LiteralTranscript.erase (msgAt [] H pub B 31) =
      .payload (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 31)).row31) := by
    rw [hmsg]; rfl
  have hrep : (eval H (queryRow31Prog AspisRR.RoundKS23.node pub st payload)).2.1 =
      chalAt [] H pub B 31 := by
    rw [hst', hpay, chalAt_eq_samp H pub B 31]
    exact queryRow31Prog_reply_eq AspisRR.RoundKS23.node pub H (prefixOf [] H pub B 31)
      (msgAt [] H pub B 31) (OpeningRecordCodec.message (openRule (prefixOf [] H pub B 31)).row31)
      herase _ (openRow_frame_bytes .final (openRule (prefixOf [] H pub B 31)).row31)
  have hq31 := queryRow31Prog_eq_queryAnswers5 pub H st payload
  dsimp only at hq31
  rw [hacc, hrep] at hq31
  exact hq31

theorem row32_step_eq_chalAt
    (pub : AspisRR.Public) (H : Bytes → State)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (st : State)
    (hst : st = (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 31).2) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let b := blockAnswers5 H st 32 []
    b.advanced = (chalAt [] H pub B 32).2 ∧
    Semantic.sample b.squeezed = q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B 32))) := by
  dsimp only
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  have hst' : st = UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (prefixOf [] H pub B 32)) := by
    rw [hst, ← stateOf_prefix_eq H pub B 31 32 rfl]
  have hmsg : msgAt [] H pub B 32 = .payload rhoMsg := by
    change rowMsg [] B 32 (prefixOf [] H pub B 32) = _
    unfold rowMsg
    rw [ite_eq_right (by omega)]
    exact baseC_32 semRule r0 c1w c2Rule openRule vRule (prefixOf [] H pub B 32)
  have herase : LiteralTranscript.erase (msgAt [] H pub B 32) = .payload rhoMsg := by
    rw [hmsg]; rfl
  have hrep : (eval H (plainOpenRowProg AspisRR.RoundKS23.node pub st 32 [])).2.1 =
      chalAt [] H pub B 32 := by
    rw [hst', chalAt_eq_samp H pub B 32]
    exact plainOpenRowProg_reply_eq AspisRR.RoundKS23.node pub H (prefixOf [] H pub B 32)
      32 (by omega) (by omega) (by omega) (by omega)
      (msgAt [] H pub B 32) rhoMsg herase [] (openRow_frame_bytes .rho ())
  have hstep := plainOpenRow_step_eq pub H st 32 []
  dsimp only at hstep
  rw [hrep] at hstep
  exact ⟨hstep.1, hstep.2.2.2 rfl⟩

/-! ## 4. Row-31 Query List Alignment (`List.ofFn (q22 ·).val = qs`) -/

theorem queries_of_row31_accepted
    (D : LiteralByteProtocol.Decoder) (E : LiteralByteProtocol.Extractor)
    (H : Bytes → State) (pub : AspisRR.Public)
    (B : HonestTranscriptW5.Step)
    (qs : List Nat) (s32 : State)
    (h31 : chalAt [] H pub B 31 = UnifiedSampler.liftQuery (.ok qs, s32))
    (q22 : Fin 22 → Fin 262144)
    (hq : OraclePortSelectedDraft.queries (AspisOneTx.take33 (erased D E [] H pub B 40)) = some q22) :
    qs = List.ofFn (fun i : Fin 22 => (q22 i).val) := by
  have hent := erased_entry D E [] H pub B 40 31 (by omega)
  have htake : (AspisOneTx.take33 (erased D E [] H pub B 40)).rounds[31]? =
      (erased D E [] H pub B 40).rounds[31]? := by
    unfold AspisOneTx.take33
    simp
  unfold OraclePortSelectedDraft.queries at hq
  rw [htake, hent, h31] at hq
  simp only [UnifiedSampler.liftQuery, Bind.bind, Option.bind] at hq
  unfold LiteralQueryRead.decode at hq
  by_cases hgood : qs.Nodup ∧ qs.length = 22 ∧ ∀ x ∈ qs, x < 262144
  · rw [dite_eq_left hgood] at hq
    have hq_eq : (AspisV8R19.R412LegalQueryEnumeration.legalOfList qs hgood.1 hgood.2.1 hgood.2.2).val = q22 :=
      Option.some.inj hq
    rw [← hq_eq]
    exact (AspisV8R19.R412LegalQueryEnumeration.enum_legalOfList qs hgood.1 hgood.2.1 hgood.2.2).symm
  · rw [dite_eq_right hgood] at hq
    cases hq

end CpAlign
end
