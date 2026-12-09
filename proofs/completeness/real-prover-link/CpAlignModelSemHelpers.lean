import PlatformWord
import CpAlignTranscriptSeq
import CpAlignSemRounds
import CpAlignCircleRows
import CpAlignZeroPadAccept
import R2LRepairJoinEvents

/-!
# CpAlign Stages 5–17 Model-to-Model Helpers (`CpAlignModelSemHelpers`)

Focused, standalone helpers for `CpAlignModelSem`:
1. `foldRow_congr_lt`, `restrictReady21_finiteReady`, `restrictReady_finiteReady`, `encodeQ23_eq_encodeLow_seq`.
2. `sum_coeff_mul_rawVector` (general dot-product identity for all 7 opening functional rows).
3. `columnsAt23_col26_eq_hs` & `rustSem_cols_eq_columnsAt23` (all 29 columns match `columnsAt23`).
4. `row25_payload_eq_encodeClaims`, `row26_payload_eq_encodeEndpoint`, `row25_step_eq_chalAt`, `row26_step_eq_chalAt`.
5. `sumcheck_loop_eq_chalAt` (10-round semantic sumcheck induction, rows `15..24`).
6. `row14_of_semRun_success_sem` (symbolic `row14` extraction over free `es1 es2`).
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
open AspisR1.SemanticCoefficientCodec AspisR1.OraclePortCompactDraft
open AspisRefine AspisRefine.CompleteV2 AspisRefine.NonVacuityW12
open AspisRefine.HonestTranscriptW5 AspisRefine.HonestFinalRowsW5 AspisRefine.HonestFrontW5
open AspisRefine.HonestFrontCausalW13 AspisRefine.HonestCausalProgsW17
open AspisRefine.HonestConcreteCompleteW17 AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32 AspisRefine.HonestExplicitAcceptW17
open AspisRefine.OpeningRustW12 AspisRefine.HonestOpeningCausalW13
open AspisRefine.HonestOpeningCausalW14 AspisRefine.HonestOpeningClaims
open AspisRefine.HonestOpeningRows AspisRefine.HonestOpeningFolds
open AspisRefine.HonestWordPacking AspisRefine.HonestStoredRoots
open AspisRefine.NodeMerkleW14 AspisRefine.PayloadW10 AspisRefine.IdentifyW6
open AspisRefine.ComposeW8 AspisRefine.G37 AspisRefine.TraceLink
open AspisRefine.PublicWitnessW14 AspisRefine.HonestProviderW15
open PVSim PVSim.Prelude PVSim.PreludeJoin PVSim.Semantic PVSim.Causal PVSim.ConsumerBridge
open PVSim.Round23.Provenance
open PTOP.R2L PTOP.R2L.S8 PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ProtocolRecords
open PTOP.TraceModelP PTOP.TracePhysP PTOP.ComposeArithmetic23P
open PTOP.ComposeObligations26P PTOP.ComposeArithmetic27P
open PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close
open CpLink CpTrace

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal
  pvG Native.domain NonVacuityW12.honestTrace honestReg extraCoefficients
  PVSim.Causal.preludeCode PVSim.Causal.treeCode PVSim.Causal.semanticCode
  baseRuleCausal prefixOf HonestOpeningClaims.lowDot

/-! ## 1. Pure Helpers: `foldRow`, `restrictReady`, `encodeQ23`, `sum_coeff_mul_rawVector` -/

theorem foldRow_congr_lt (x : AspisRR.Public) (H : Bytes → State)
    (d1 d2 : PModel.Input) (h : Nat)
    (hp : ∀ i, i < 2 ^ h → d1.payload i = d2.payload i)
    (hs : ∀ i, i < 2 ^ h → d1.salt i = d2.salt i) :
    ∀ depth, depth ≤ h → ∀ pos, pos < 2 ^ (h - depth) →
      PModel.foldRow x H d1 depth pos = PModel.foldRow x H d2 depth pos := by
  intro depth
  induction depth with
  | zero =>
    intro _ pos hpos
    simp only [PModel.foldRow, PModel.leafWord, hp pos hpos, hs pos hpos]
  | succ depth ih =>
    intro hle pos hpos
    have hpow : 2 ^ (h - depth) = 2 * 2 ^ (h - (depth + 1)) := by
      have : h - depth = (h - (depth + 1)) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    simp only [PModel.foldRow, PModel.parentRow]
    rw [ih (by omega) (2 * pos) (by omega), ih (by omega) (2 * pos + 1) (by omega)]

theorem restrictReady21_finiteReady (r : PVSim.Prelude.Ready) :
    restrictReady21 (finiteReady r) = restrictReady21 r := by
  unfold restrictReady21 finiteReady finiteSalts
  rfl

private theorem lift_unlift_lowWide (w : LowWide) :
    ComposeW8.lowOf (PayloadW10.unlift w.val) = w := by
  have hex : ∃ q : QM31Exact, IdentifyW6.lift q = w.val := by
    refine ⟨w.val.re, ?_⟩
    rcases w with ⟨⟨re, im⟩, hw⟩
    have him : im = 0 := hw
    subst him
    rfl
  apply Subtype.ext
  change IdentifyW6.lift (PayloadW10.unlift w.val) = w.val
  unfold PayloadW10.unlift
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

theorem encodeQ23_eq_encodeLow_seq {n : Nat} (v : Values4 n) (vs : Fin n → LowWide)
    (hv : ∀ i : Fin n, MRep (v i) = qm31Equiv.symm (PayloadW10.unlift (vs i).val)) :
    (encodeQ23 v).1 = FixedWidthDecoder.encode encodeLow vs := by
  unfold encodeQ23 FixedWidthDecoder.encode
  dsimp only
  rw [List.ofFn_eq_map, List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  have hvi : v i = q4OfQM31Exact (PayloadW10.unlift (vs i).val) := by
    apply MRep.injective
    rw [hv i]
    exact qm31Equiv_mrep_of_q4_eq rfl
  rw [hvi, wide_q4OfQM31Exact_eq_encodeLow, lift_unlift_lowWide]

/-- Exact dot-product identity connecting `HonestOpeningClaims.dot` to linear functionals on
`PTOP.TraceModelP.Column F 10` via `PTOP.LateRowsPivot.rawVector`. -/
theorem sum_coeff_mul_rawVector {F : Type} [Field F]
    (order : _root_.Equiv (Fin 1024) (Fin 10 → Bool))
    (L : Column F 10 →ₗ[F] F) (col : Column F 10) :
    ∑ i : Fin 1024, PTOP.LateRowsPivot.coefficient order col i *
      PTOP.LateRowsPivot.rawVector order L i = L col := by
  have hcol : col = ∑ i : Fin 1024, col (order i) • Pi.single (order i) (1 : F) := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (order.symm r)]
    · simp [Pi.single_eq_same]
    · intro i _ hi
      have hne : order i ≠ r := fun h => hi (order.injective (by simp [h]))
      rw [Pi.single_eq_of_ne (Ne.symm hne), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  conv_rhs => rw [hcol]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.map_smul, smul_eq_mul]
  rfl

/-! ## 2. Lane 26 & All 29 Columns Alignment (`RustSem.cols` = `columnsAt23`) -/

/-- Lane 26 of `columnsAt23` equals `MRep (hs.getD b.val zero)` on every physical row `b`! -/
theorem columnsAt23_col26_eq_hs
    (c : CompiledPayment) (readyRaw : PVSim.Prelude.Ready)
    (lamQ chiQ : Q4) (raw hs : List Q4)
    (hraw : helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) SRep
      (WR c).pre (WR c).index (WR c).variant lamQ chiQ = .ok raw)
    (hpad : PVSim.Semantic.applyPadding
      (padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
        (restrictReady21 readyRaw)) raw = .ok hs)
    (b : Fin 1024) :
    columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
      (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw)
      (MRep lamQ) (MRep chiQ) 26 (PTOP.TracePhysP.physEquiv b) =
    MRep (hs.getD b.val PVSim.Semantic.zero) := by
  set padRec := padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
    (restrictReady21 readyRaw)
  have hph : (protocolLayout (PR c)).phys = PTOP.TracePhysP.physEquiv := by
    rw [protocolLayout_eq_pvLayout c]; rfl
  have hg : (PR c).g = pvG := pvG_eq_PR_g c
  have hraw_eq : raw = List.ofFn (fun k : Fin 1024 => MRep.symm
      (PTOP.TraceValidityP.helperR (WR c).pre (WR c).index (WR c).variant (MRep lamQ) (MRep chiQ)
        (PTOP.TracePhysP.physEquiv k))) := by
    unfold helperAllSlots23 at hraw
    split_ifs at hraw with hcl
    · have hinj := Except.ok.inj hraw
      rw [← hinj]
      refine congrArg List.ofFn (funext fun k => ?_)
      change MRep.symm (PTOP.TraceValidityP.helperR (WR c).pre (WR c).index (WR c).variant
        (SRep lamQ) (SRep chiQ) ((protocolLayout (PR c)).phys k)) = _
      rw [hph]; rfl
  have hsem_add_zero : ∀ q : Q4, PVSim.Semantic.add q PVSim.Semantic.zero = q := fun q => by
    funext i; apply Fin.ext
    simp only [PVSim.Semantic.add, PVSim.Semantic.zero, Fin.val_zero, add_zero, Nat.mod_eq_of_lt (q i).isLt]
  have hsem_zero_add : ∀ q : Q4, PVSim.Semantic.add PVSim.Semantic.zero q = q := fun q => by
    funext i; apply Fin.ext
    simp only [PVSim.Semantic.add, PVSim.Semantic.zero, Fin.val_zero, zero_add, Nat.mod_eq_of_lt (q i).isLt]
  have hMRep_zero : MRep PVSim.Semantic.zero = 0 := by
    have h0 : q4OfQM31Exact 0 = PVSim.Semantic.zero := by funext i; fin_cases i <;> rfl
    have h1 := qm31Equiv_mrep_of_q4_eq h0
    rw [map_zero] at h1
    exact h1.symm
  let mF : Q4 → PTOP.Satisfier.F := fun q => MRep q
  have hmF_zero : mF PVSim.Semantic.zero = 0 := hMRep_zero
  have hhs_val : mF (hs.getD b.val PVSim.Semantic.zero) =
      PTOP.TraceValidityP.helperR (WR c).pre (WR c).index (WR c).variant (mF lamQ) (mF chiQ)
        (PTOP.TracePhysP.physEquiv b) +
      mF (padRec.values b) := by
    unfold PVSim.Semantic.applyPadding at hpad
    split_ifs at hpad with hbad
    have hhs_eq : hs = raw.zipWith PVSim.Semantic.add ((List.finRange 1024).map padRec.values) :=
      (Except.ok.inj hpad).symm
    push Not at hbad
    have hact_zero : ∀ i : Fin 1024, padRec.active i = true → padRec.values i = PVSim.Semantic.zero :=
      fun i hi => hbad.2.1 i hi
    have hraw_len : raw.length = 1024 := by rw [hraw_eq, List.length_ofFn]
    have hmap_len : ((List.finRange 1024).map padRec.values).length = 1024 := by simp
    have hget : hs.getD b.val PVSim.Semantic.zero =
        PVSim.Semantic.add (raw.getD b.val PVSim.Semantic.zero) (padRec.values b) := by
      rw [hhs_eq, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
          List.getElem?_eq_getElem (by rw [hraw_len]; exact b.isLt),
          List.getElem?_eq_getElem (by rw [hmap_len]; exact b.isLt)]
      simp only [Option.getD_some, List.getElem_map, List.getElem_finRange]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hraw_len]; exact b.isLt)]
      rfl
    rw [hget]
    by_cases hca : R0P.CopyActiveRow b
    · have hact_b : padRec.active b = true := by
        change decide ((protocolLayout (PR c)).phys b ∉ PTOP.LinkModelPivot.allInactive modelPivot (PR c).g) = true
        rw [hph, hg]
        exact decide_eq_true (fun hmem => (mem_allInactive_pvG_iff b).mp hmem hca)
      rw [hact_zero b hact_b, hsem_add_zero, hmF_zero, add_zero]
      rw [hraw_eq, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left b.isLt]
      exact Equiv.apply_symm_apply MRep _
    · have hhr0 : PTOP.TraceValidityP.helperR (WR c).pre (WR c).index (WR c).variant (mF lamQ) (mF chiQ)
          (PTOP.TracePhysP.physEquiv b) = 0 := by
        unfold PTOP.TraceValidityP.helperR
        have hrb : R0P.rowOf (PTOP.TracePhysP.physEquiv b) = b := PTOP.TracePhysP.physEquiv.symm_apply_apply b
        change (if R0P.CopyActiveRow (R0P.rowOf (PTOP.TracePhysP.physEquiv b)) then _ else 0) = 0
        rw [hrb, ite_eq_right hca]
      have hraw_b : raw.getD b.val PVSim.Semantic.zero = PVSim.Semantic.zero := by
        rw [hraw_eq, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left b.isLt]
        dsimp only [Option.getD_some]
        apply MRep.injective
        change mF (MRep.symm (PTOP.TraceValidityP.helperR (WR c).pre (WR c).index (WR c).variant
          (mF lamQ) (mF chiQ) (PTOP.TracePhysP.physEquiv b))) = mF PVSim.Semantic.zero
        rw [hmF_zero]
        exact (Equiv.apply_symm_apply MRep _).trans hhr0
      rw [hraw_b, hsem_zero_add, hhr0, zero_add]
  change columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
      (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw)
      (mF lamQ) (mF chiQ) 26 (PTOP.TracePhysP.physEquiv b) = mF (hs.getD b.val PVSim.Semantic.zero)
  rw [hhs_val]
  unfold columnsAt23 sourceColumns
  rw [Pi.add_apply, Pi.add_apply]
  unfold aColumns bColumns aLane
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  change (0 : PTOP.Satisfier.F) + _ = _
  rw [zero_add, map_add (balanceColumnsAt modelPivot (PR c).g.inactive), Pi.add_apply, Pi.add_apply]
  simp only [balanceColumnsAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  change balancedAt modelPivot (PR c).g.inactive
      (witnessAt23 modelPivot (PR c).g (WR c).pre (WR c).index (WR c).variant (mF lamQ) (mF chiQ) 26)
      (PTOP.TracePhysP.physEquiv b) +
    balancedAt modelPivot (PR c).g.inactive
      (PTOP.ConcreteSources2Pivot.bSource2 modelPivot (PR c).g MBase
        (PTOP.TraceModelP.elig modelPivot (PR c).g) (PTOP.TraceModelP.depR modelPivot (PR c).g)
        (readyPair23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower (restrictReady21 readyRaw)).2 26)
      (PTOP.TracePhysP.physEquiv b) = _
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · have hw26 : witnessAt23 modelPivot (PR c).g (WR c).pre (WR c).index (WR c).variant (mF lamQ) (mF chiQ) 26 =
        PTOP.TraceValidityP.helperR (WR c).pre (WR c).index (WR c).variant (mF lamQ) (mF chiQ) := by
      funext r; simp [witnessAt23]
    rw [hw26]
    simp only [balancedAt, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hp : PTOP.TracePhysP.physEquiv b = modelPivot
    · rw [ite_eq_left hp]
      have h0 : PTOP.TraceValidityP.helperR (WR c).pre (WR c).index (WR c).variant (mF lamQ) (mF chiQ)
          (PTOP.TracePhysP.physEquiv b) = 0 := by
        have hmem : PTOP.TracePhysP.physEquiv b ∈ PTOP.LinkModelPivot.allInactive modelPivot pvG := by
          rw [hp]; exact Finset.mem_insert_self _ _
        have hna : ¬ R0P.CopyActiveRow b := (mem_allInactive_pvG_iff b).mp hmem
        unfold PTOP.TraceValidityP.helperR
        have hrb : R0P.rowOf (PTOP.TracePhysP.physEquiv b) = b := PTOP.TracePhysP.physEquiv.symm_apply_apply b
        change (if R0P.CopyActiveRow (R0P.rowOf (PTOP.TracePhysP.physEquiv b)) then _ else 0) = 0
        rw [hrb, ite_eq_right hna]
      rw [h0, neg_eq_zero]
      apply Finset.sum_eq_zero
      intro r hr
      have hmem : r ∈ PTOP.LinkModelPivot.allInactive modelPivot pvG := by
        rw [hg] at hr; exact Finset.mem_insert_of_mem hr
      have hna : ¬ R0P.CopyActiveRow (R0P.rowOf r) := by
        have hr' : PTOP.TracePhysP.physEquiv (R0P.rowOf r) = r := PTOP.TracePhysP.physEquiv.apply_symm_apply r
        rw [← hr'] at hmem
        exact (mem_allInactive_pvG_iff (R0P.rowOf r)).mp hmem
      unfold PTOP.TraceValidityP.helperR
      rw [ite_eq_right hna]
    · rw [ite_eq_right hp]
  · unfold mF padRec padding23
    dsimp only
    refine Eq.trans ?_ (Equiv.apply_symm_apply MRep _).symm
    rw [hph]
    simp only [balanceColumnsAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk]

/-- All 29 columns of `RustSem` match `columnsAt23` cell-for-cell on all 1,024 physical rows! -/
theorem rustSem_cols_eq_columnsAt23
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (hidx : (WR c).index = x.nextPairIndex)
    (hvar : (WR c).variant = x.variant)
    (H : Bytes → State) (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k8 : Fin 8) (readyRaw : PVSim.Prelude.Ready)
    (hp_eq : pvPairOfRun H (runOf k8).1 (runOf k8).2 =
      readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw))
    (P : LiteralTranscript.Prefix) (lam chi : QM31Exact)
    (hP0 : PayloadW10.prefixQ P 0 = lam) (hP1 : PayloadW10.prefixQ P 1 = chi)
    (lamQ chiQ : Q4) (hlam : q4OfQM31Exact lam = lamQ) (hchi : q4OfQM31Exact chi = chiQ)
    (raw hs : List Q4)
    (hraw : helperAllSlots23 modelPivot (PR c).g (protocolLayout (PR c)) SRep
      (WR c).pre (WR c).index (WR c).variant lamQ chiQ = .ok raw)
    (hpad : PVSim.Semantic.applyPadding
      (padding23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
        (restrictReady21 readyRaw)) raw = .ok hs)
    (r : RustSem)
    (hC : r.C = rustMaskedTrace (NonVacuityW12.honestTrace x w hwh.1) ((slicerOfPVSim H runOf).slice coins k8).m)
    (hh1 : r.h1 = h1OfPrefix (honestReg x (NonVacuityW12.honestTrace x w hwh.1))
      (ActiveW10.schedRows ((honestReg x (NonVacuityW12.honestTrace x w hwh.1)).map HelperColumnW8.RLink.row))
      (HonestHelperW2.samplePad ((slicerOfPVSim H runOf).slice coins k8).padDraws) P)
    (hg : r.g = ((slicerOfPVSim H runOf).slice coins k8).gCol)
    (hd : r.d = balancedD ((slicerOfPVSim H runOf).slice coins k8).dRaw)
    (l : Fin 29) (b : Fin 1024) :
    qm31Equiv.symm (r.cols l b) =
      columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower
        (WR c).pre (WR c).index (WR c).variant (restrictReady21 readyRaw)
        (MRep lamQ) (MRep chiQ) l (PTOP.TracePhysP.physEquiv b) := by
  unfold RustSem.cols
  by_cases hl16 : l.val < 16
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hC]
    have hl_eq : l = ⟨(⟨l.val, hl16⟩ : Fin 16).val, by omega⟩ := Fin.ext rfl
    have hbase := rustMaskedTrace_eq_columnsAt23_base c x w hwh htrace H runOf coins k8 readyRaw hp_eq
      (MRep lamQ) (MRep chiQ) ⟨l.val, hl16⟩ b
    dsimp only at hbase
    rw [← hl_eq] at hbase
    exact (qm31Equiv_symm_embedQ _).trans hbase
  · by_cases hl26 : l.val < 26
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hC]
      have hk : l.val - 16 < 10 := by omega
      have hl_eq : l = ⟨16 + (⟨l.val - 16, hk⟩ : Fin 10).val, by omega⟩ := Fin.ext (by dsimp; omega)
      have hmo := rustMaskedTrace_eq_columnsAt23_maskOnly c x w hwh H runOf coins k8 readyRaw hp_eq
        (MRep lamQ) (MRep chiQ) ⟨l.val - 16, hk⟩ b
      dsimp only at hmo
      rw [← hl_eq] at hmo
      exact (qm31Equiv_symm_embedQ _).trans hmo
    · by_cases hl26e : l.val = 26
      · rw [ite_eq_left hl26e, hh1]
        have hl_eq : l = (26 : Fin 29) := Fin.ext hl26e
        rw [hl_eq]
        exact (h1OfPrefix_eq_applyPadding c x w hwh htrace hidx hvar H runOf coins k8 readyRaw hp_eq
          P lam chi hP0 hP1 lamQ chiQ hlam hchi raw hs hraw hpad b).trans
          (columnsAt23_col26_eq_hs c readyRaw lamQ chiQ raw hs hraw hpad b).symm
      · by_cases hl27 : l.val = 27
        · rw [ite_eq_right hl26e, ite_eq_left hl27, hg]
          have hl_eq : l = (27 : Fin 29) := Fin.ext hl27
          rw [hl_eq]
          exact gCol_eq_columnsAt23 c H runOf coins k8 readyRaw hp_eq (MRep lamQ) (MRep chiQ) b
        · have hl28 : l.val = 28 := by have := l.isLt; omega
          rw [ite_eq_right hl26e, ite_eq_right hl27, ite_eq_left hl28, hd]
          have hl_eq : l = (28 : Fin 29) := Fin.ext hl28
          rw [hl_eq]
          exact balancedD_eq_columnsAt23 c H runOf coins k8 readyRaw hp_eq (MRep lamQ) (MRep chiQ) b

/-! ## 3. Rows 25 & 26 Step & Payload Alignment -/

/-- Exact byte alignment for row 25 (`claimsRecord` = `HonestOpeningClaims.row25`). -/
theorem row25_payload_eq_encodeClaims
    (r : RustSem) (C_pv : Columns MF 10)
    (hcols : ∀ (l : Fin 29) (b : Fin 1024),
      qm31Equiv.symm (r.cols l b) = C_pv l (PTOP.TracePhysP.physEquiv b))
    (cs : List LowWide) (z0 z1 : WideExact)
    (halpha : ∀ k : Fin 10,
      SelectedOpeningFunctionals.alpha (cs.map Subtype.val) k = IdentifyW6.lift (r.alpha k))
    (alphaPV : List Q4)
    (halphaPV : alphaPV = List.ofFn (fun i : Fin 10 => q4OfQM31Exact (r.alpha i))) :
    (encodeQ23 (fun i : Fin 116 =>
      let claims := PTOP.EarlyRows.row25 (extraCoefficients pvG.order pvG.first) pvG.shift
        (alphaPV.map MRep) C_pv
      MRep.symm (if h : i.val < 87 then claims.1 ⟨i.val / 29, by omega⟩ ⟨i.val % 29, by omega⟩
        else claims.2 ⟨i.val - 87, by omega⟩))).1 =
    SelectedFieldSequenceCodec.encodeLow
      (HonestOpeningClaims.row25 (coeffsOfRust r) (HonestOpeningRows.rows cs z0 z1)) := by
  have hrow25_bz := HonestOpeningCausalW13.row25_eq_beforeZ0 r cs z0 z1 halpha
  rw [hrow25_bz]
  unfold SelectedFieldSequenceCodec.encodeLow
  apply encodeQ23_eq_encodeLow_seq
  intro i
  rw [Equiv.apply_symm_apply]
  have hamap : alphaPV.map MRep = List.ofFn (fun k : Fin 10 => qm31Equiv.symm (r.alpha k)) := by
    rw [halphaPV, List.map_ofFn]
    exact congrArg List.ofFn (funext fun k => (qm31Equiv_mrep_of_q4_eq rfl).symm)
  rw [hamap]
  unfold ComposeW8.beforeZ0
  by_cases hi : i.val < 87
  · rw [dite_eq_left hi, dite_eq_left hi]
    dsimp only [ComposeW8.lowOf]
    rw [PayloadW10.unlift_lift]
    exact (claimsRust_eq_row25 r C_pv hcols r.alpha ⟨i.val / 29, by omega⟩ ⟨i.val % 29, by omega⟩).symm
  · rw [dite_eq_right hi, dite_eq_right hi]
    dsimp only [ComposeW8.lowOf]
    rw [PayloadW10.unlift_lift]
    have h8 : (List.ofFn (fun k : Fin 10 => qm31Equiv.symm (r.alpha k))).getD 8 0 =
        qm31Equiv.symm (r.alpha 8) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by decide)]; rfl
    have h9 : (List.ofFn (fun k : Fin 10 => qm31Equiv.symm (r.alpha k))).getD 9 0 =
        qm31Equiv.symm (r.alpha 9) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by decide)]; rfl
    unfold PTOP.EarlyRows.row25
    dsimp only
    rw [h8, h9]
    exact (extraRust_eq_extraL (r.cols ⟨i.val - 87, by omega⟩) (C_pv ⟨i.val - 87, by omega⟩)
      (hcols ⟨i.val - 87, by omega⟩) (r.alpha 8) (r.alpha 9)).symm

theorem lowDot_val {n : Nat} (a b : Fin n → LowWide) :
    (HonestOpeningClaims.lowDot a b).val = ∑ i : Fin n, (a i).val * (b i).val := by
  unfold HonestOpeningClaims.lowDot; rfl

private theorem vec7_5 {α : Type} (v0 v1 v2 v3 v4 v5 v6 : α) : ![v0, v1, v2, v3, v4, v5, v6] 5 = v5 := rfl
private theorem vec7_6 {α : Type} (v0 v1 v2 v3 v4 v5 v6 : α) : ![v0, v1, v2, v3, v4, v5, v6] 6 = v6 := rfl

theorem functionals_5_eq (alpha : Fin 10 → PTOP.Satisfier.F) (zx zy : Fin 2 → PTOP.Satisfier.F) :
    PTOP.LateRowsPivot.functionals pvG.order pvG.first modelPivot pvG.inactive alpha pvG.shift zx zy 5 =
      (PTOP.LateRowsPivot.circleL (zx 0) (zy 0)).comp (PTOP.LateRowsPivot.coefficient pvG.order).toLinearMap := by
  unfold PTOP.LateRowsPivot.functionals; exact vec7_5 ..

theorem functionals_6_eq (alpha : Fin 10 → PTOP.Satisfier.F) (zx zy : Fin 2 → PTOP.Satisfier.F) :
    PTOP.LateRowsPivot.functionals pvG.order pvG.first modelPivot pvG.inactive alpha pvG.shift zx zy 6 =
      (PTOP.LateRowsPivot.circleL (zx 1) (zy 1)).comp (PTOP.LateRowsPivot.coefficient pvG.order).toLinearMap := by
  unfold PTOP.LateRowsPivot.functionals; exact vec7_6 ..

theorem chalAt_eq_samp (H : Bytes → State) (pub : AspisRR.Public)
    (B : HonestTranscriptW5.Step) (n : Nat) :
    chalAt [] H pub B n =
      (eval H (LiteralByteSampler.samp n (prefixOf [] H pub B n) (msgAt [] H pub B n)).toProgram).2 := rfl

theorem stateOf_prefix_eq (H : Bytes → State) (pub : AspisRR.Public)
    (B : HonestTranscriptW5.Step) (m n : Nat) (hmn : m + 1 = n) :
    UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (prefixOf [] H pub B n)) = (chalAt [] H pub B m).2 := by
  subst hmn; exact stateOf_prefix_succ H pub B m

private theorem withQ_chQ (r : RustSem) (ch : Fin 25 → QM31Exact) :
    (PayloadW10.withQ r ch).chQ = ch := rfl

private theorem withQ_maskFn (r : RustSem) (ch : Fin 25 → QM31Exact) :
    (PayloadW10.withQ r ch).maskFn = r.maskFn := rfl

private theorem withQ_claimsFn (r : RustSem) (ch : Fin 25 → QM31Exact) :
    (PayloadW10.withQ r ch).claimsFn = r.claimsFn := rfl

private theorem withQ_cols (r : RustSem) (ch : Fin 25 → QM31Exact) :
    (PayloadW10.withQ r ch).cols = r.cols := rfl

private theorem withQ_termFn (r : RustSem) (ch : Fin 25 → QM31Exact) :
    (PayloadW10.withQ r ch).termFn = r.termFn := rfl

private theorem coefficient_apply (ord : _root_.Equiv (Fin 1024) (Fin 10 → Bool))
    (col : Column PTOP.Satisfier.F 10) (i : Fin 1024) :
    PTOP.LateRowsPivot.coefficient ord col i = col (ord i) := rfl

private theorem coeffAt_of_poly (f : SemanticPrefixCodec.Full) (j : Fin 10)
    (cs : Fin 28 → LowWide) (h : (f ⟨15 + j.val, by omega⟩).val = .polynomial cs) :
    SemanticPayloadView.coeffAt f j = cs := by
  unfold SemanticPayloadView.coeffAt
  cases hf : f ⟨15 + j.val, by omega⟩ with
  | mk v prop =>
    rw [hf] at h
    dsimp only at h
    subst h
    rfl

private theorem payloadBytes_of_poly (p : SemanticRecordCodec.Payload)
    (cs : Fin 28 → LowWide) (h : p = .polynomial cs) :
    SemanticRecordCodec.payloadBytes p = FixedWidthDecoder.encode encodeLow cs := by
  rw [h]; rfl

/-- Exact byte alignment for row 26 (`endpointRecord` = `HonestOpeningClaims.row26`). -/
theorem row26_payload_eq_encodeEndpoint
    (r : RustSem) (C_pv : Columns PTOP.Satisfier.F 10)
    (hcols : ∀ (l : Fin 29) (b : Fin 1024),
      qm31Equiv.symm (r.cols l b) = C_pv l (PTOP.TracePhysP.physEquiv b))
    (cs : List LowWide) (z0 z1 : WideExact)
    (alpha : Fin 10 → PTOP.Satisfier.F) (zx zy : Fin 2 → PTOP.Satisfier.F)
    (halpha : ∀ k : Fin 10,
      SelectedOpeningFunctionals.alpha (cs.map Subtype.val) k = wideEquiv (Native.embedding (alpha k)))
    (hz0x : (HonestOpeningRows.circles z0 z1 0).val.1 = wideEquiv (Native.embedding (zx 0)))
    (hz0y : (HonestOpeningRows.circles z0 z1 0).val.2 = wideEquiv (Native.embedding (zy 0)))
    (hz1x : (HonestOpeningRows.circles z0 z1 1).val.1 = wideEquiv (Native.embedding (zx 1)))
    (hz1y : (HonestOpeningRows.circles z0 z1 1).val.2 = wideEquiv (Native.embedding (zy 1)))
    (pt0 : Circle4)
    (hpt0x : MRep pt0.1 = zx 0) (hpt0y : MRep pt0.2 = zy 0) :
    (encodeQ23 (fun l : Fin 29 =>
      MRep.symm (PTOP.LateRowsPivot.circleL (MRep pt0.1) (MRep pt0.2)
        (PTOP.LateRowsPivot.coefficient pvG.order (C_pv l))))).1 =
    SelectedFieldSequenceCodec.encodeLow
      (HonestOpeningClaims.row26 (coeffsOfRust r) (HonestOpeningRows.rows cs z0 z1)) := by
  unfold SelectedFieldSequenceCodec.encodeLow
  apply encodeQ23_eq_encodeLow_seq
  intro l
  rw [Equiv.apply_symm_apply, hpt0x, hpt0y]
  have hval : (HonestOpeningClaims.row26 (coeffsOfRust r) (HonestOpeningRows.rows cs z0 z1) l).val =
      wideEquiv (Native.embedding (PTOP.LateRowsPivot.circleL (zx 0) (zy 0)
        (PTOP.LateRowsPivot.coefficient pvG.order (C_pv l)))) := by
    have hdot_def : (HonestOpeningClaims.row26 (coeffsOfRust r) (HonestOpeningRows.rows cs z0 z1) l).val =
        ∑ i : Fin 1024, (coeffsOfRust r l i).val * (HonestOpeningRows.rows cs z0 z1 5 i).val := by
      unfold HonestOpeningClaims.row26 HonestOpeningClaims.value
      exact lowDot_val _ _
    rw [hdot_def]
    have hdot := sum_coeff_mul_rawVector pvG.order
      ((PTOP.LateRowsPivot.circleL (zx 0) (zy 0)).comp
        (PTOP.LateRowsPivot.coefficient pvG.order).toLinearMap) (C_pv l)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hdot
    rw [← hdot, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [HonestOpeningCausalW13.coeffsOfRust_val,
      honestOpeningRows_eq_rawVector cs z0 z1 alpha zx zy halpha hz0x hz0y hz1x hz1y 5 i,
      functionals_5_eq alpha zx zy,
      map_mul, map_mul]
    refine congrArg₂ HMul.hMul ?_ rfl
    rw [coefficient_apply]
    have hord : pvG.order i = PTOP.TracePhysP.physEquiv (LibraW6.rowS2 i) := by
      rw [pvG_order_eq, s2Row_eq_rowS2]
    have hcol_i : qm31Equiv.symm (r.cols l (LibraW6.rowS2 i)) = C_pv l (pvG.order i) := by
      rw [hord]; exact hcols l (LibraW6.rowS2 i)
    change IdentifyW6.lift (r.cols l (LibraW6.rowS2 i)) =
      wideEquiv (algebraMap FieldInstance54.QM31 FieldInstance54.WideE (C_pv l (pvG.order i)))
    rw [← hcol_i, wideEquiv_algebraMap, RingEquiv.apply_symm_apply]
  have hlow : IdentifyW6.lift (PayloadW10.unlift
      (HonestOpeningClaims.row26 (coeffsOfRust r) (HonestOpeningRows.rows cs z0 z1) l).val) =
      (HonestOpeningClaims.row26 (coeffsOfRust r) (HonestOpeningRows.rows cs z0 z1) l).val := by
    have h := congrArg Subtype.val
      (lift_unlift_lowWide (HonestOpeningClaims.row26 (coeffsOfRust r) (HonestOpeningRows.rows cs z0 z1) l))
    exact h
  have hlhs : wideEquiv (Native.embedding (PTOP.LateRowsPivot.circleL (zx 0) (zy 0)
      (PTOP.LateRowsPivot.coefficient pvG.order (C_pv l)))) =
      IdentifyW6.lift (PayloadW10.unlift
        (HonestOpeningClaims.row26 (coeffsOfRust r) (HonestOpeningRows.rows cs z0 z1) l).val) := by
    rw [hlow, hval]
  have hrhs : IdentifyW6.lift (PayloadW10.unlift
      (HonestOpeningClaims.row26 (coeffsOfRust r) (HonestOpeningRows.rows cs z0 z1) l).val) =
      wideEquiv (Native.embedding (qm31Equiv.symm (PayloadW10.unlift
        (HonestOpeningClaims.row26 (coeffsOfRust r) (HonestOpeningRows.rows cs z0 z1) l).val))) := by
    change IdentifyW6.lift _ = wideEquiv (algebraMap FieldInstance54.QM31 FieldInstance54.WideE _)
    rw [wideEquiv_algebraMap, RingEquiv.apply_symm_apply]
  exact (algebraMap MF FieldInstance54.WideE).injective (wideEquiv.injective (hlhs.trans hrhs))

/-- Row 25 transcript step on any `baseRuleCausal`. -/
theorem row25_step_eq_chalAt
    (pub : AspisRR.Public) (H : Bytes → State)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (st : State)
    (hst : st = (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 24).2)
    (payload : Bytes)
    (hpay : payload = SelectedFieldSequenceCodec.encodeLow
      ((openRule (prefixOf [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 25)).row25)) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let u := rowAnswers4 pub H st 25 4 payload
    u.advanced = (chalAt [] H pub B 25).2 ∧
    Semantic.sample u.squeezed = q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B 25))) := by
  dsimp only
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  have hst' : st = UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (prefixOf [] H pub B 25)) := by
    rw [hst, ← stateOf_prefix_eq H pub B 24 25 rfl]
  have hmsg : msgAt [] H pub B 25 =
      .payload (CircleRecordCodec.message (openRule (prefixOf [] H pub B 25)).row25) := by
    change rowMsg [] B 25 (prefixOf [] H pub B 25) = _
    unfold rowMsg
    rw [ite_eq_right (by omega)]
    exact baseC_25 semRule r0 c1w c2Rule openRule vRule (prefixOf [] H pub B 25)
  have herase : LiteralTranscript.erase (msgAt [] H pub B 25) =
      .payload (CircleRecordCodec.message (openRule (prefixOf [] H pub B 25)).row25) := by
    rw [hmsg]; rfl
  have hrep : (eval H (plainSemRowProg AspisRR.RoundKS23.node pub st 25 4 payload)).2.1 =
      chalAt [] H pub B 25 := by
    rw [hst', hpay, chalAt_eq_samp H pub B 25]
    exact plainSemRowProg_reply_eq AspisRR.RoundKS23.node pub H (prefixOf [] H pub B 25)
      (prefix_statement [] H pub B 25) 25 (by omega) (by omega) (by omega) (by omega)
      (msgAt [] H pub B 25) (CircleRecordCodec.message (openRule (prefixOf [] H pub B 25)).row25)
      herase 4 _ (circleRow_frame_bytes 0 (openRule (prefixOf [] H pub B 25)).row25)
  have hstep := plainSemRow_step_eq pub H st 25 (by omega) 4 payload
  dsimp only at hstep
  rw [hrep] at hstep
  exact hstep

/-- Row 26 transcript step + reseed on any `baseRuleCausal` (when `pub.tag = 2`). -/
theorem row26_step_eq_chalAt
    (pub : AspisRR.Public) (htag : pub.tag = 2) (H : Bytes → State)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (st : State)
    (hst : st = (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 25).2)
    (payload : Bytes)
    (hpay : payload = SelectedFieldSequenceCodec.encodeLow
      ((openRule (prefixOf [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 26)).row26)) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let v := rowAnswers4 pub H st 26 5 payload
    H (OpeningFrame5.start 2 v.advanced).address = (chalAt [] H pub B 26).2 ∧
    Semantic.sample v.squeezed = q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B 26))) := by
  dsimp only
  set B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
  have hst' : st = UnifiedSampler.stateOf SelectedTranscriptParams.params
      (LiteralTranscript.erasePrefix (prefixOf [] H pub B 26)) := by
    rw [hst, ← stateOf_prefix_eq H pub B 25 26 rfl]
  have hmsg : msgAt [] H pub B 26 =
      .payload (CircleRecordCodec.message (openRule (prefixOf [] H pub B 26)).row26) := by
    change rowMsg [] B 26 (prefixOf [] H pub B 26) = _
    unfold rowMsg
    rw [ite_eq_right (by omega)]
    exact baseC_26 semRule r0 c1w c2Rule openRule vRule (prefixOf [] H pub B 26)
  have herase : LiteralTranscript.erase (msgAt [] H pub B 26) =
      .payload (CircleRecordCodec.message (openRule (prefixOf [] H pub B 26)).row26) := by
    rw [hmsg]; rfl
  have hrep : (eval H (reseedSemRowProg AspisRR.RoundKS23.node pub st 5 payload)).2.1 =
      chalAt [] H pub B 26 := by
    rw [hst', hpay, chalAt_eq_samp H pub B 26]
    exact reseedSemRowProg_reply_eq AspisRR.RoundKS23.node pub H (prefixOf [] H pub B 26)
      (prefix_statement [] H pub B 26) (msgAt [] H pub B 26)
      (CircleRecordCodec.message (openRule (prefixOf [] H pub B 26)).row26)
      herase 5 _ (circleRow_frame_bytes 1 (openRule (prefixOf [] H pub B 26)).row26)
  have hstep := reseedSemRow26_eq pub htag H st 5 payload
  dsimp only at hstep
  rw [hrep] at hstep
  exact hstep

/-! ## 4. Sumcheck 10-Round Induction (Rows `15..24`) -/

-- expensive: unfolding the sumcheck loop against chalAt (deep recursion and whnf)
set_option maxHeartbeats 400000 in
set_option maxRecDepth 2048 in
theorem sumcheck_loop_eq_chalAt
    (c : CompiledPayment) (pub : AspisRR.Public) (H : Bytes → State)
    (semRule : LiteralTranscript.Prefix → SemanticPrefixCodec.Full)
    (r0 : State) (c1w : LiteralTranscript.C1Word)
    (c2Rule : LiteralTranscript.Prefix → LiteralTranscript.C2Word)
    (openRule : LiteralTranscript.Prefix → SelectedOpeningData.Payloads)
    (vRule : LiteralTranscript.Prefix → LiteralTranscript.VWord)
    (C_pv : Columns MF 10) (sem : PVSim.Semantic.Success)
    (rBase : RustSem)
    (hmaskFn : rBase.maskFn = honestMaskFn)
    (hclaimsFn : rBase.claimsFn = PointClaimsW7.claimsRust rBase)
    (hcols : ∀ (l : Fin 29) (b : Fin 1024),
      qm31Equiv.symm (rBase.cols l b) = C_pv l (PTOP.TracePhysP.physEquiv b))
    (hsem_chal : PTOP.ComposeArithmetic22P.semanticChallenges22 MRep (restrictSemantic21 sem) =
      semChalOfPre (fun i : Fin 14 =>
        PayloadW10.unlift (chalVal (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) i.val))))
    (heta : MRep ((restrictSemantic21 sem).later.getD 12 PVSim.Semantic.zero) =
      qm31Equiv.symm (PayloadW10.unlift (chalVal (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) 14))))
    (hterm : ∀ (claims : Fin 3 → Fin 29 → QM31Exact) (pt : Fin 10 → QM31Exact),
      qm31Equiv.symm (rBase.termFn claims pt) =
        CompileB.sourceTerminal c.payment c.compiled
          (fun p l => qm31Equiv.symm (claims p (uLane l)))
          (List.ofFn (fun i => qm31Equiv.symm (pt i)))
          (semChalOfPre (fun i : Fin 14 =>
            PayloadW10.unlift (chalVal (chalAt [] H pub (baseRuleCausal semRule r0 c1w c2Rule openRule vRule) i.val)))))
    (hsem_poly : ∀ (j : Fin 10),
      let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
      let Pf := prefixOf [] H pub B
      let rj := PayloadW10.withQ rBase (PayloadW10.prefixQ (Pf (15 + j.val)))
      (semRule (Pf (15 + j.val)) ⟨15 + j.val, by omega⟩).val =
        .polynomial (fun k : Fin 28 => ComposeW8.lowOf ((rj.round j).coeff k.val))) :
    let B := baseRuleCausal semRule r0 c1w c2Rule openRule vRule
    let a4 := liftArith421 (arithmetic423 modelPivot pvG MBase pvLayout MWords MTower MRep
      (WR c).pre (WR c).index (WR c).variant (CompileB.sourceTerminal c.payment c.compiled) realModelEarlyGuard)
    ∀ (n rIdx : Nat) (hrn : rIdx + n = 10) (cur : Cursor4),
      cur.state = (chalAt [] H pub B (14 + rIdx)).2 →
      cur.alpha = List.ofFn (fun i : Fin rIdx =>
        q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B (15 + i.val))))) →
      (eval H (sumcheckCode a4 (C_pv, restrictSemantic21 sem) sem pub n rIdx cur)).2.cut = none →
      let out := (eval H (sumcheckCode a4 (C_pv, restrictSemantic21 sem) sem pub n rIdx cur)).2
      out.cursor.state = (chalAt [] H pub B 24).2 ∧
      out.cursor.alpha = List.ofFn (fun i : Fin 10 =>
        q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B (15 + i.val))))) ∧
      out.rows.length = n ∧
      (∀ (j : Fin n),
        ∃ z : Row4, out.rows[j.val]? = some z ∧
          z.row = 15 + rIdx + j.val ∧
          z.payload = FixedWidthDecoder.encode encodeLow
            (SemanticPayloadView.coeffAt
              (semRule (prefixOf [] H pub B (15 + rIdx + j.val))) ⟨rIdx + j.val, by omega⟩)) := by
  intro B a4 n
  induction n with
  | zero =>
    intro rIdx hrn cur hst hal hcut
    have hr10 : rIdx = 10 := by omega
    subst hr10
    dsimp only [sumcheckCode, eval] at hcut ⊢
    refine ⟨hst, hal, rfl, fun j => absurd j.isLt (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro rIdx hrn cur hst hal hcut
    set Pf := prefixOf [] H pub B
    set zCol : ArithmeticColumns23 MF := (C_pv, restrictSemantic21 sem)
    have hrlt : rIdx < 10 := by omega
    let jFin : Fin 10 := ⟨rIdx, hrlt⟩
    unfold sumcheckCode at hcut ⊢
    dsimp only at hcut ⊢
    set v := roundPolynomial4 a4 zCol cur rIdx
    by_cases hb : a4.boundaryOk v cur.running = true
    · rw [ite_eq_left hb] at hcut ⊢
      simp only [eval_bind, rowCode4_eval] at hcut ⊢
      set zRow := rowAnswers4 pub H cur.state (15 + rIdx) 2 (a4.encodeRound v).1
      by_cases he : a4.extraMaskOk rIdx (cur.alpha ++ [zRow.challenge]) = true
      · rw [ite_eq_left he] at hcut ⊢
        simp only [eval_bind, eval] at hcut ⊢
        have htail_cut : (eval H (sumcheckCode a4 zCol sem pub m (rIdx + 1)
            (acceptedRound4 a4 cur v zRow))).2.cut = none := by
          simpa [prepend4] using hcut
        set rj := PayloadW10.withQ rBase (PayloadW10.prefixQ (Pf (15 + rIdx)))
        have hch_pre : (fun i : Fin 14 => rj.chQ ⟨i.val, by omega⟩) =
            (fun i : Fin 14 => PayloadW10.unlift (chalVal (chalAt [] H pub B i.val))) := by
          funext i
          rw [withQ_chQ]
          exact prefixQ_eq_chalAt H pub B (15 + rIdx) ⟨i.val, by omega⟩ (by dsimp only; have := i.isLt; omega)
        have hch14 : rj.chQ 14 = PayloadW10.unlift (chalVal (chalAt [] H pub B 14)) := by
          rw [withQ_chQ]
          exact prefixQ_eq_chalAt H pub B (15 + rIdx) ⟨14, by omega⟩ (by dsimp only; omega)
        have hrj_mask : rj.maskFn = honestMaskFn := by rw [withQ_maskFn]; exact hmaskFn
        have hrj_cols : ∀ (l : Fin 29) (b : Fin 1024),
            qm31Equiv.symm (rj.cols l b) = C_pv l (PTOP.TracePhysP.physEquiv b) := by
          intro l b
          change qm31Equiv.symm ((PayloadW10.withQ rBase (PayloadW10.prefixQ (Pf (15 + rIdx)))).cols l b) = _
          rw [withQ_cols]
          exact hcols l b
        have hrj_claims : rj.claimsFn = PointClaimsW7.claimsRust rj := by
          rw [withQ_claimsFn, hclaimsFn]
          funext al j l
          unfold PointClaimsW7.claimsRust
          rw [withQ_cols]
        have hrj_term : ∀ (claims : Fin 3 → Fin 29 → QM31Exact) (pt : Fin 10 → QM31Exact),
            qm31Equiv.symm (rj.termFn claims pt) =
              CompileB.sourceTerminal c.payment c.compiled
                (fun p l => qm31Equiv.symm (claims p (uLane l)))
                (List.ofFn (fun i => qm31Equiv.symm (pt i)))
                (semChalOfPre (fun i : Fin 14 => rj.chQ ⟨i.val, by omega⟩)) := by
          intro claims pt
          rw [withQ_termFn, hch_pre]
          exact hterm claims pt
        have hround_k : ∀ k : Fin 28,
            MRep (v k) = qm31Equiv.symm ((rj.round jFin).coeff k.val) := by
          intro k
          have hrr := rustSem_round_eq_interpolate23 c rj hrj_mask
            hrj_claims C_pv hrj_cols (restrictSemantic21 sem)
            (by rw [hch_pre]; exact hsem_chal)
            (by rw [hch14]; exact heta)
            hrj_term jFin k
          rw [hrr]
          have hal_map : cur.alpha.map MRep =
              List.ofFn (fun i : Fin rIdx => qm31Equiv.symm (rj.alpha ⟨i.val, by omega⟩)) := by
            rw [hal, List.map_ofFn]
            refine congrArg List.ofFn (funext fun i => ?_)
            have hqi : rj.alpha ⟨i.val, by omega⟩ =
                PayloadW10.unlift (chalVal (chalAt [] H pub B (15 + i.val))) := by
              change rj.chQ ⟨15 + i.val, by omega⟩ = _
              rw [withQ_chQ]
              exact prefixQ_eq_chalAt H pub B (15 + rIdx) ⟨15 + i.val, by omega⟩ (by dsimp only; have := i.isLt; omega)
            rw [hqi]
            exact (qm31Equiv_mrep_of_q4_eq rfl).symm
          change MRep (interpolate23 pvG MRep
            (fun s : Fin 28 => MRep.symm (cube (9 - rIdx) (fun suf =>
              oracle23 pvG MRep (CompileB.sourceTerminal c.payment c.compiled) (C_pv, restrictSemantic21 sem)
                (cur.alpha.map MRep ++ pvG.nodes s :: suf)))) k) = _
          rw [hal_map]
        have hpj : (semRule (Pf (15 + rIdx)) ⟨15 + rIdx, by omega⟩).val =
            .polynomial (fun k : Fin 28 => ComposeW8.lowOf ((rj.round jFin).coeff k.val)) :=
          hsem_poly jFin
        have hco_all : SemanticPayloadView.coeffAt (semRule (Pf (15 + rIdx))) jFin =
            fun k : Fin 28 => ComposeW8.lowOf ((rj.round jFin).coeff k.val) :=
          coeffAt_of_poly (semRule (Pf (15 + rIdx))) jFin _ hpj
        have hpay_eq : (a4.encodeRound v).1 =
            FixedWidthDecoder.encode encodeLow
              (SemanticPayloadView.coeffAt (semRule (Pf (15 + rIdx))) jFin) := by
          change (encodeQ23 v).1 = _
          apply encodeQ23_eq_encodeLow_seq
          intro k
          rw [hco_all]
          dsimp only [ComposeW8.lowOf]
          rw [PayloadW10.unlift_lift]
          exact hround_k k
        have htag_eq : (2 : Fin 256) =
            SemanticRecordCodec.payloadTag (semRule (Pf (15 + rIdx)) ⟨15 + rIdx, by omega⟩) := by
          unfold SemanticRecordCodec.payloadTag
          rw [hpj]
        have hbytes_eq : (a4.encodeRound v).1 =
            SemanticRecordCodec.payloadBytes (semRule (Pf (15 + rIdx)) ⟨15 + rIdx, by omega⟩).val := by
          rw [hpay_eq, hco_all]
          exact (payloadBytes_of_poly (semRule (Pf (15 + rIdx)) ⟨15 + rIdx, by omega⟩).val _ hpj).symm
        have hstep := semRow_step_eq_chalAt pub H semRule r0 c1w c2Rule openRule vRule
          (15 + rIdx) (by omega) (by omega) cur.state
          (by simpa [show 15 + rIdx - 1 = 14 + rIdx by omega] using hst)
          2 (a4.encodeRound v).1 htag_eq hbytes_eq
        dsimp only at hstep
        have hz_st : zRow.advanced = (chalAt [] H pub B (15 + rIdx)).2 := hstep.1
        have hz_ch : zRow.challenge =
            q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B (15 + rIdx)))) := hstep.2
        have hnext_st : (acceptedRound4 a4 cur v zRow).state = (chalAt [] H pub B (14 + (rIdx + 1))).2 := by
          change zRow.advanced = _
          rw [hz_st, show 14 + (rIdx + 1) = 15 + rIdx by omega]
        have hnext_al : (acceptedRound4 a4 cur v zRow).alpha =
            List.ofFn (fun i : Fin (rIdx + 1) =>
              q4OfQM31Exact (PayloadW10.unlift (chalVal (chalAt [] H pub B (15 + i.val))))) := by
          change cur.alpha ++ [zRow.challenge] = _
          rw [hal, hz_ch]
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.length_ofFn] at h2
            by_cases hi : i < rIdx
            · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn, List.getElem_ofFn]
            · have hi_eq : i = rIdx := by omega
              subst hi_eq
              rw [List.getElem_append_right (by simp)]
              simp only [List.length_ofFn, Nat.sub_self, List.getElem_singleton, List.getElem_ofFn]
        obtain ⟨hst_f, hal_f, hlen_f, hrows_f⟩ := ih (rIdx + 1) (by omega)
          (acceptedRound4 a4 cur v zRow) hnext_st hnext_al htail_cut
        refine ⟨hst_f, hal_f, by simp [prepend4, hlen_f], fun j => ?_⟩
        refine Fin.cases ?_ ?_ j
        · refine ⟨zRow, by simp [prepend4], by simp [zRow, rowAnswers4], ?_⟩
          simpa [zRow, rowAnswers4, jFin] using hpay_eq
        · intro k
          obtain ⟨zk, hget, hrow, hpay⟩ := hrows_f k
          refine ⟨zk, by simpa [prepend4] using hget, by simp only [Fin.val_succ]; omega, ?_⟩
          have h1 : 15 + (rIdx + 1) + k.val = 15 + rIdx + k.succ.val := by simp only [Fin.val_succ]; omega
          have h2 : (⟨(rIdx + 1) + k.val, by omega⟩ : Fin 10) = ⟨rIdx + k.succ.val, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; omega)
          simpa [h1, h2] using hpay
      · rw [ite_eq_right he] at hcut
        simp [eval] at hcut
    · rw [ite_eq_right hb] at hcut
      simp [eval] at hcut

/-! ## 5. Symbolic `row14` Extraction (Separate from `18` so kernel never unfolds `tree 18`) -/

def row14FilterSem (e : SEvent) : Option PublishedRecord8 :=
  match e with
  | .ordinary (.query (.semantic _ r _ p) _ _ _ _) =>
      if r = 14 then some (PublishedRecord8.mk r p) else none
  | _ => none

private theorem row14FilterSem_restore_relocate (n k : Nat) (e : SEvent) :
    row14FilterSem (restore n (relocate k e)) = row14FilterSem e := by
  cases e <;> rfl

private theorem row14FilterSem_tree1_none (x : AspisRR.Public) (H : Hash) (d1 : PModel.Input) (h : Nat) :
    ∀ e ∈ (eval H (treeCode x d1 h)).2.events, row14FilterSem e = none := by
  intro e he
  rw [treeCode_eval, PModel.events_exact] at he
  rcases List.mem_append.mp he with hcl | htail
  · rw [PModel.closed.eq_def] at hcl
    rcases List.mem_append.mp hcl with hlf | hnd
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlf; rfl
    · obtain ⟨l, _, hnd'⟩ := List.mem_flatMap.mp hnd
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnd'; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
    rcases htail with rfl | rfl <;> rfl

private theorem row14FilterSem_tree2_none (x : AspisRR.Public) (H : Hash) (d2 : PModel.Input) (h : Nat) :
    ∀ e ∈ Semantic.tree x H d2 h, row14FilterSem e = none := by
  intro e he
  rw [Semantic.tree_exact, Semantic.treeClosed.eq_def] at he
  rcases List.mem_append.mp he with hcl | htail
  · rw [PModel.closed.eq_def, List.map_append] at hcl
    rcases List.mem_append.mp hcl with hlf | hnd
    · obtain ⟨_, hmem, rfl⟩ := List.mem_map.mp hlf
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem; rfl
    · obtain ⟨_, hmem, rfl⟩ := List.mem_map.mp hnd
      obtain ⟨l, _, hnd'⟩ := List.mem_flatMap.mp hmem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hnd'; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
    subst htail; rfl

private theorem filterMap_restore_step_row14_sem (n : Nat) (x : AspisRR.Public) (H : Hash) (s : State)
    (row : Nat) (tag : Fin 256) (p : Bytes) :
    ((Semantic.step x H s row tag p).events.filterMap
        (fun ev => match ev with | .read _ => none | .structured e => some (restore n e))).filterMap
      row14FilterSem =
    if row = 14 then [PublishedRecord8.mk 14 p] else [] := by
  rw [Semantic.step_frames]
  by_cases hr : row = 14
  · subst hr; simp [Semantic.query, restore, row14FilterSem]
  · simp [Semantic.query, restore, row14FilterSem, hr]

private theorem filterMap_restore_rows_2_13_sem (n : Nat) (x : AspisRR.Public) (H : Hash)
    (payload : Nat → Fin 256 × Bytes) (s : State) :
    ((Semantic.rows x H payload 2 13 s).events.filterMap
        (fun ev => match ev with | .read _ => none | .structured e => some (restore n e))).filterMap
      row14FilterSem = [PublishedRecord8.mk 14 (payload 14).2] := by
  have hstep : ∀ (k row : Nat) (s0 : State), row + k = 14 →
      ((Semantic.rows x H payload row (k + 1) s0).events.filterMap
          (fun ev => match ev with | .read _ => none | .structured e => some (restore n e))).filterMap
        row14FilterSem = [PublishedRecord8.mk 14 (payload 14).2] := by
    intro k
    induction k with
    | zero =>
      intro row s0 h14
      have hr : row = 14 := by omega
      subst hr
      have h1 : (Semantic.rows x H payload 14 1 s0).events =
          (Semantic.step x H s0 14 (payload 14).1 (payload 14).2).events ++ [] := by
        rw [Semantic.rows.eq_def]; simp [Semantic.rows.eq_def]
      rw [h1, List.append_nil, filterMap_restore_step_row14_sem, ite_eq_left rfl]
    | succ j ih =>
      intro row s0 h14
      have hev_step : (Semantic.rows x H payload row (j + 1 + 1) s0).events =
          (Semantic.step x H s0 row (payload row).1 (payload row).2).events ++
          (Semantic.rows x H payload (row + 1) (j + 1)
            (Semantic.step x H s0 row (payload row).1 (payload row).2).state).events := by
        rw [Semantic.rows.eq_def]
      rw [hev_step, List.filterMap_append, List.filterMap_append,
        filterMap_restore_step_row14_sem, ite_eq_right (by omega), List.nil_append]
      exact ih (row + 1) (Semantic.step x H s0 row (payload row).1 (payload row).2).state (by omega)
  exact hstep 12 2 s rfl

private theorem row14_of_sym_sem (x : AspisRR.Public) (H H_call : Hash) (hist0 : AspisRR.History)
    (pre : List ExtraFrame) (semStart : State) (es1 es2 : List SEvent)
    (h1 : ∀ e ∈ es1, row14FilterSem e = none) (h2 : ∀ e ∈ es2, row14FilterSem e = none)
    (payload : Nat → Fin 256 × Bytes) (k : Nat) (semRun : Semantic.Run)
    (hev : semRun.events =
      (pre.map EEvent.read ++ es1.map (fun e => .structured (relocate pre.length e)) ++
        (Semantic.step x H semStart 0 0 []).events ++
        (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).events) ++
      es2.map (fun e => .structured (relocate k e)) ++
      (Semantic.rows x H payload 2 13
        (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).state).events) :
    (call3 x hist0 H_call pre.length semRun).privateRun.events.filterMap row14FilterSem =
      [PublishedRecord8.mk 14 (payload 14).2] := by
  change (semRun.events.filterMap
    (fun ev => match ev with | .read _ => none | .structured s => some (restore pre.length s))).filterMap
      row14FilterSem = _
  rw [hev]
  simp only [List.filterMap_append]
  have hpre_nil : ((pre.map EEvent.read).filterMap
      (fun ev => match ev with | .read _ => none | .structured s => some (restore pre.length s))) = [] := by
    rw [List.filterMap_map]
    exact List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
  have he1_nil : ((es1.map (fun e => EEvent.structured (relocate pre.length e))).filterMap
      (fun ev => match ev with | .read _ => none | .structured s => some (restore pre.length s))).filterMap
      row14FilterSem = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rw [List.mem_filterMap] at he
    obtain ⟨ev, hev_m, hfm⟩ := he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hev_m
    simp only [Option.some.injEq] at hfm; subst hfm
    rw [row14FilterSem_restore_relocate]
    exact h1 e0 he0
  have he2_nil : ((es2.map (fun e => EEvent.structured (relocate k e))).filterMap
      (fun ev => match ev with | .read _ => none | .structured s => some (restore pre.length s))).filterMap
      row14FilterSem = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rw [List.mem_filterMap] at he
    obtain ⟨ev, hev_m, hfm⟩ := he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hev_m
    simp only [Option.some.injEq] at hfm; subst hfm
    rw [row14FilterSem_restore_relocate]
    exact h2 e0 he0
  rw [hpre_nil, List.filterMap_nil, he1_nil, he2_nil,
    filterMap_restore_step_row14_sem, filterMap_restore_step_row14_sem,
    ite_eq_right (by omega), ite_eq_right (by omega), filterMap_restore_rows_2_13_sem]
  simp

private theorem semRun_events_of_success_sem (x : AspisRR.Public) (H : Hash) (a : Nat)
    (c0 : Coins) (store0 : Store) (ready : Ready) (semStart : State) (prior : List EEvent)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (semSucc : Semantic.Success)
    (hsem : (eval H (semanticCode x a c0 store0 ready semStart prior helper pad enc mask)).2.outcome =
      .success semSucc) :
    let z0 := Semantic.step x H semStart 0 0 []
    let z1 := Semantic.step x H z0.state 1 0 []
    let before := prior ++ z0.events ++ z1.events
    let d2 := Semantic.c2Input a ready semSucc.helper (fun _ => enc (restrictReady ready))
    ∃ k : Nat,
      (eval H (semanticCode x a c0 store0 ready semStart prior helper pad enc mask)).2.events =
        before ++
        (Semantic.tree x H d2 18).map (fun e => .structured (relocate k e)) ++
        (Semantic.rows x H (Semantic.payloads (Semantic.root x H d2 18)
          (mask (restrictReady ready) semSucc.helper)) 2 13 z1.state).events := by
  dsimp only
  rw [semanticCode_eval] at hsem ⊢
  dsimp only at hsem ⊢
  unfold semanticFrom3 at hsem ⊢
  dsimp only at hsem ⊢
  cases hh : helper (Semantic.step x H semStart 0 0 []).value
      (Semantic.step x H (Semantic.step x H semStart 0 0 []).state 1 0 []).value with
  | error why => rw [hh] at hsem; simp at hsem
  | ok raw =>
    rw [hh] at hsem; dsimp only at hsem ⊢
    cases hp : pad raw with
    | error why => rw [hp] at hsem; simp at hsem
    | ok hs =>
      rw [hp] at hsem; dsimp only at hsem ⊢
      by_cases hl : hs.length ≠ 1024
      · rw [ite_eq_left hl] at hsem; simp at hsem
      · rw [ite_eq_right hl] at hsem ⊢
        by_cases hsum : Semantic.sum hs ≠ Semantic.zero
        · rw [ite_eq_left hsum] at hsem; simp at hsem
        · rw [ite_eq_right hsum] at hsem ⊢
          simp only [Semantic.Outcome.success.injEq] at hsem
          subst hsem
          exact ⟨_, rfl⟩

theorem row14_of_semRun_success_sem (x : AspisRR.Public) (H H_call : Hash) (hist0 : AspisRR.History)
    (a : Nat) (c0 : Coins) (store0 : Store) (ready : Ready) (pre : List ExtraFrame)
    (helper : Semantic.Helper) (pad : Semantic.Pad) (enc : Semantic.EncodeC2) (mask : Semantic.MaskSum)
    (semSucc : Semantic.Success)
    (hsem : (eval H (semanticCode x a c0 store0 ready
      (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
      (pre.map EEvent.read ++ (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events.map
        (fun e => .structured (relocate pre.length e)))
      helper pad enc mask)).2.outcome = .success semSucc) :
    let tree1 := (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2
    let prior := pre.map EEvent.read ++ tree1.events.map (fun e => .structured (relocate pre.length e))
    let semRun := (eval H (semanticCode x a c0 store0 ready (lastState3 tree1) prior helper pad enc mask)).2
    (call3 x hist0 H_call pre.length semRun).privateRun.events.filterMap row14FilterSem =
      [PublishedRecord8.mk 14 (Semantic.wide (mask (restrictReady ready) semSucc.helper))] := by
  obtain ⟨k, hev⟩ := semRun_events_of_success_sem x H a c0 store0 ready
    (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
    (pre.map EEvent.read ++ (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events.map
      (fun e => .structured (relocate pre.length e)))
    helper pad enc mask semSucc hsem
  exact row14_of_sym_sem x H H_call hist0 pre
    (lastState3 (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2)
    (eval H (treeCode x (PVSim.PreludeJoin.input a ready) 18)).2.events
    (Semantic.tree x H (Semantic.c2Input a ready semSucc.helper (fun _ => enc (restrictReady ready))) 18)
    (row14FilterSem_tree1_none x H _ 18)
    (row14FilterSem_tree2_none x H _ 18)
    (Semantic.payloads
      (Semantic.root x H (Semantic.c2Input a ready semSucc.helper (fun _ => enc (restrictReady ready))) 18)
      (mask (restrictReady ready) semSucc.helper))
    k _ hev

end CpAlign
end
