import PlatformWord
import CpAlignC1Encode
import CpLinkCircle

/-!
# CpAlign Stage 17 & Check 7: Circle Sampling, `¬ RefusedEqualCirclePoints`, & 7 Functional Rows (`CpAlignCircleRows`)

Proves the complete model-to-model alignment for **Stage 17** and **Check 7**:

1. **Unconditional Circle Sampler Identity (`circleSample4_eq_circleSampleParameter`)**:
   For BOTH `t.im ≠ 0` (accepted branch) AND `t.im = 0` (fallback branch — where
   `fallbackParameter4 false = (0,0,1,0) = circleFallbackParameter0` and
   `fallbackParameter4 true = (1,0,1,0) = circleFallbackParameter1`), PVSim's
   `PVSim.Causal.circleSample4 second ans` equals G32's
   `R0P.SemSource.circleSampleParameter0` / `circleSampleParameter1`!
2. **Check 7 Discharge (`not_refusedEqualCirclePoints_of_ne`)**:
   Whenever `circleSample4 false ans0 ≠ circleSample4 true ans1`, G32's Check 7
   (`RefusedEqualCirclePoints P`) is FALSE!
3. **All 7 Opening Functional Rows (`honestOpeningRows_eq_rawVector`)**:
   For all `j : Fin 7` and `i : Fin 1024`, G32's `HonestOpeningRows.rows cs z0 z1 j i` equals
   PVSim's `PTOP.Satisfier.Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order (PTOP.LateRowsPivot.functionals ...) i)`!
   - Row 0: `inactiveLAt` = `coeffWeight rowEquiv (indicator copyInactiveRows)`
   - Rows 1–3: `mleL (claimPoints pvG.shift alpha k)` = `tensorPoint (SemanticTransport.points alpha k)`
   - Row 4: `extraL (extraCoefficients pvG.order pvG.first)` = `R0P.SemSource.libraWeight`
   - Rows 5–6: `circleL (zx k) (zy k)` = `SelectedCircleWeightModel.circleWeight`
4. **Rows `25..28` Payload Alignment (`row25_eq_claimsRecord`, `row26_eq_endpoint0`, `row27_eq_endpoint1`, `row28_eq_inactive`)**:
   Exact field-by-field alignment of G32's `HonestOpeningClaims.row25/26/27/28` with PVSim's
   `arithmetic423.claimsRecord`, `arithmetic423.endpointRecord`, and `arithmetic523.inactive`!
-/

set_option autoImplicit false

noncomputable section
namespace CpAlign

open scoped BigOperators
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisR1 hiding childIndex
open AspisRefine AspisRefine.CompleteV2 AspisRefine.HonestOpeningClaims
open AspisRefine.HonestOpeningRows AspisRefine.HonestConcreteFullG32
open AspisRefine.HonestFinalRowsW5 AspisRefine.HonestFrontCausalW13
open AspisRefine.HonestPolynomialCodec AspisR1.SemanticCoefficientCodec
open AspisV8R19.SourceDuplexStep
open PVSim PVSim.Semantic PVSim.Causal
open PTOP.R2L.Glue PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ProtocolRecords
open PTOP.TraceModelP PTOP.TracePhysP PTOP.ComposeArithmetic23P
open PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend.Quick CpLink

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
private theorem pvG_order_eq (i : Fin 1024) :
    pvG.order i = PTOP.TracePhysP.physEquiv (PTOP.ProtocolRecords.s2Row i) := rfl

private theorem pvG_first_eq (k : Fin 56) :
    pvG.first k = ⟨k.val, by omega⟩ := rfl

private theorem pvG_shift_eq : pvG.shift = Native.shift := rfl

attribute [local irreducible] pvG Native.domain

private theorem wideEquiv_symm_algebraMap_qm31 (x : MF) :
    wideEquiv.symm (algebraMap R0P.SemSource.CircleParam WideExact (qm31Equiv x)) =
      Native.embedding x := by
  apply wideEquiv.injective
  rw [RingEquiv.apply_symm_apply]
  exact (wideEquiv_algebraMap x).symm

/-! ## 1. Unconditional Circle Sampler Identity & Check 7 Discharge -/

private theorem realRep_fallbackParameter4 (second : Bool) :
    ManySpend.Quick.realRep (PVSim.Causal.fallbackParameter4 second) =
      qm31Equiv.symm (if second then R0P.SemSource.circleFallbackParameter1
                      else R0P.SemSource.circleFallbackParameter0) := by
  cases second
  · rw [CpLink.realRep_eq_limbs]
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
      (simp only [PVSim.Causal.fallbackParameter4, FieldInstance54.limbsToQM31,
        R0P.SemSource.circleFallbackParameter0, FieldInstanceVb.m31Res_cast, qm31Equiv,
        Bool.false_eq_true, ↓reduceIte]; rfl)
  · rw [CpLink.realRep_eq_limbs]
    apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
      (simp only [PVSim.Causal.fallbackParameter4, FieldInstance54.limbsToQM31,
        R0P.SemSource.circleFallbackParameter1, FieldInstanceVb.m31Res_cast, qm31Equiv,
        ↓reduceIte]; rfl)

private theorem circleTry4_eq_some_of_im_ne_zero (q : Q4)
    (him : (ManySpend.Quick.realRep q).im ≠ 0) :
    PVSim.Causal.circleTry4 q = some (PVSim.Causal.circleMap4 q) := by
  unfold PVSim.Causal.circleTry4
  have h1 : PVSim.Causal.qa4 PVSim.Causal.qone4 (PVSim.Causal.qm4 q q) ≠ PVSim.Semantic.zero := by
    intro hzero
    have hrep := congrArg ManySpend.Quick.realRep hzero
    rw [CpLink.realRep_qa4, CpLink.realRep_qone4, CpLink.realRep_qm4, CpLink.realRep_zero, ← sq] at hrep
    exact him (CpLink.pole_imp_im_eq_zero (ManySpend.Quick.realRep q) hrep)
  have h2 : ¬ (q 2 = 0 ∧ q 3 = 0) := by
    intro ⟨h2, h3⟩
    apply him
    rw [CpLink.realRep_eq_limbs]
    apply QuadraticAlgebra.ext <;>
      simp [FieldInstance54.limbsToQM31, h2, h3, FieldInstanceVb.m31Res_cast]
  simp [h1, h2]

private theorem circleTry4_eq_none_of_im_eq_zero (q : Q4)
    (him : (ManySpend.Quick.realRep q).im = 0) :
    PVSim.Causal.circleTry4 q = none := by
  unfold PVSim.Causal.circleTry4
  have h23 : q 2 = 0 ∧ q 3 = 0 := by
    rw [CpLink.realRep_eq_limbs] at him
    have hr := congrArg QuadraticAlgebra.re him
    have hi := congrArg QuadraticAlgebra.im him
    change FieldInstance54.m31Res (q 2) = 0 at hr
    change FieldInstance54.m31Res (q 3) = 0 at hi
    rw [FieldInstanceVb.m31Res_cast] at hr hi
    constructor
    · apply Fin.ext
      have hv := congrArg ZMod.val hr
      simp only [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (q 2).isLt] at hv
      exact hv
    · apply Fin.ext
      have hv := congrArg ZMod.val hi
      simp only [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (q 3).isLt] at hv
      exact hv
  by_cases h1 : PVSim.Causal.qa4 PVSim.Causal.qone4 (PVSim.Causal.qm4 q q) = PVSim.Semantic.zero
  · simp [h1]
  · simp [h1, h23]

private theorem circleMap4_eq_chord_point (q : Q4) (him : (ManySpend.Quick.realRep q).im ≠ 0) :
    (qm31Equiv (ManySpend.Quick.realRep (PVSim.Causal.circleMap4 q).1),
     qm31Equiv (ManySpend.Quick.realRep (PVSim.Causal.circleMap4 q).2)) =
      AspisV8R19.SamplerCirclePolicy.point (qm31Equiv (ManySpend.Quick.realRep q)) := by
  have hcm := CpLink.realRep_circleMap4 q
    (by intro h0; exact him (CpLink.pole_imp_im_eq_zero _ h0))
  have hcm1 := congrArg Prod.fst hcm
  have hcm2 := congrArg Prod.snd hcm
  dsimp only at hcm1 hcm2
  unfold AspisV8R19.SamplerCirclePolicy.point
  apply Prod.ext
  · rw [hcm1]
    simp only [map_div₀, map_sub, map_add, map_one, map_mul, map_pow, sq]
    congr 1 <;> ring
  · rw [hcm2]
    simp only [map_div₀, map_add, map_one, map_mul, map_ofNat, map_pow, sq]
    congr 1 <;> ring

/-- **Stage 17a — Unconditional Circle Sampler Equality**:
For EVERY oracle answer `ans : State` (whether `t.im ≠ 0` or `t.im = 0`) and `second : Bool`,
G32's `circleSampleParameter0`/`1` on `t = qm31Equiv (MRep (PVSim.Semantic.sample ans))` equals
the embedded PVSim `circleSample4 second ans`! -/
theorem circleSampleParameter_eq_circleSample4 (second : Bool) (ans : State) :
    let t : R0P.SemSource.CircleParam := qm31Equiv (MRep (PVSim.Semantic.sample ans))
    let pt := if second then R0P.SemSource.circleSampleParameter1 t
              else R0P.SemSource.circleSampleParameter0 t
    wideEquiv.symm pt.val.1 = Native.embedding (MRep (PVSim.Causal.circleSample4 second ans).1) ∧
    wideEquiv.symm pt.val.2 = Native.embedding (MRep (PVSim.Causal.circleSample4 second ans).2) := by
  dsimp only
  set q := PVSim.Semantic.sample ans
  set t : R0P.SemSource.CircleParam := qm31Equiv (MRep q)
  have hMRep_real : MRep = ManySpend.Quick.realRep := rfl
  by_cases him : t.im = 0
  · -- Rejected branch: both fall back to `circleFallbackParameter0`/`1` = `fallbackParameter4`!
    have him_mf : (ManySpend.Quick.realRep q).im = 0 := him
    have htry_none : PVSim.Causal.circleTry4 q = none := circleTry4_eq_none_of_im_eq_zero q him_mf
    have hfb_im : (ManySpend.Quick.realRep (PVSim.Causal.fallbackParameter4 second)).im ≠ 0 := by
      rw [realRep_fallbackParameter4]
      cases second
      · exact R0P.SemSource.circleFallbackParameter0_im
      · exact R0P.SemSource.circleFallbackParameter1_im
    have htry_fb : PVSim.Causal.circleTry4 (PVSim.Causal.fallbackParameter4 second) =
        some (PVSim.Causal.circleMap4 (PVSim.Causal.fallbackParameter4 second)) :=
      circleTry4_eq_some_of_im_ne_zero _ hfb_im
    have hcs : PVSim.Causal.circleSample4 second ans =
        PVSim.Causal.circleMap4 (PVSim.Causal.fallbackParameter4 second) := by
      unfold PVSim.Causal.circleSample4
      rw [htry_none, htry_fb]
      rfl
    have hcm := circleMap4_eq_chord_point (PVSim.Causal.fallbackParameter4 second) hfb_im
    rw [realRep_fallbackParameter4, RingEquiv.apply_symm_apply] at hcm
    cases second
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcm ⊢
      unfold R0P.SemSource.circleSampleParameter0
      rw [R0P.SemSource.circleSampleParameterWith_rejected _ _ him]
      unfold R0P.SemSource.circleFallback0 R0P.SemSource.embedCirclePoint
      dsimp only
      have hcm1 := congrArg Prod.fst hcm
      have hcm2 := congrArg Prod.snd hcm
      dsimp only at hcm1 hcm2
      rw [hcs, ← hcm1, ← hcm2]
      exact ⟨wideEquiv_symm_algebraMap_qm31 _, wideEquiv_symm_algebraMap_qm31 _⟩
    · simp only [↓reduceIte] at hcm ⊢
      unfold R0P.SemSource.circleSampleParameter1
      rw [R0P.SemSource.circleSampleParameterWith_rejected _ _ him]
      unfold R0P.SemSource.circleFallback1 R0P.SemSource.embedCirclePoint
      dsimp only
      have hcm1 := congrArg Prod.fst hcm
      have hcm2 := congrArg Prod.snd hcm
      dsimp only at hcm1 hcm2
      rw [hcs, ← hcm1, ← hcm2]
      exact ⟨wideEquiv_symm_algebraMap_qm31 _, wideEquiv_symm_algebraMap_qm31 _⟩
  · -- Accepted branch: both evaluate `AspisV8R19.SamplerCirclePolicy.point t` = `circleMap4 q`!
    have him_mf : (ManySpend.Quick.realRep q).im ≠ 0 := him
    have htry_some : PVSim.Causal.circleTry4 q = some (PVSim.Causal.circleMap4 q) :=
      circleTry4_eq_some_of_im_ne_zero q him_mf
    have hcs : PVSim.Causal.circleSample4 second ans = PVSim.Causal.circleMap4 q := by
      unfold PVSim.Causal.circleSample4
      rw [htry_some]
      rfl
    have hcm := circleMap4_eq_chord_point q him_mf
    have hcm1 := congrArg Prod.fst hcm
    have hcm2 := congrArg Prod.snd hcm
    dsimp only at hcm1 hcm2
    have ht_eq : t = qm31Equiv (ManySpend.Quick.realRep q) := rfl
    cases second
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold R0P.SemSource.circleSampleParameter0
      rw [R0P.SemSource.circleSampleParameterWith_accepted _ _ him]
      unfold R0P.SemSource.embedCirclePoint
      dsimp only
      rw [hcs, ht_eq, ← hcm1, ← hcm2]
      exact ⟨wideEquiv_symm_algebraMap_qm31 _, wideEquiv_symm_algebraMap_qm31 _⟩
    · simp only [↓reduceIte]
      unfold R0P.SemSource.circleSampleParameter1
      rw [R0P.SemSource.circleSampleParameterWith_accepted _ _ him]
      unfold R0P.SemSource.embedCirclePoint
      dsimp only
      rw [hcs, ht_eq, ← hcm1, ← hcm2]
      exact ⟨wideEquiv_symm_algebraMap_qm31 _, wideEquiv_symm_algebraMap_qm31 _⟩

/-- **Check 7 Discharge (`¬ RefusedEqualCirclePoints`)**:
Whenever PVSim's two sampled circle points `circleSample4 false ans0` and
`circleSample4 true ans1` are distinct, G32's Check 7 (`RefusedEqualCirclePoints P`) is FALSE! -/
theorem not_refusedEqualCirclePoints_of_ne
    (P : LiteralTranscript.Prefix) (ans0 ans1 : State)
    (h25 : SelectedChallengeMap.rhoOf (readChal P 25) = qm31Equiv (MRep (PVSim.Semantic.sample ans0)))
    (h26 : SelectedChallengeMap.rhoOf (readChal P 26) = qm31Equiv (MRep (PVSim.Semantic.sample ans1)))
    (hne : PVSim.Causal.circleSample4 false ans0 ≠ PVSim.Causal.circleSample4 true ans1) :
    ¬ RefusedEqualCirclePoints P := by
  unfold RefusedEqualCirclePoints
  intro heq
  apply hne
  have hc0 := circleSampleParameter_eq_circleSample4 false ans0
  have hc1 := circleSampleParameter_eq_circleSample4 true ans1
  simp only [Bool.false_eq_true, ↓reduceIte] at hc0
  simp only [↓reduceIte] at hc1
  have h1 : (HonestOpeningRows.circles (readChal P 25) (readChal P 26) 0).val =
      (HonestOpeningRows.circles (readChal P 25) (readChal P 26) 1).val :=
    congrArg Subtype.val heq
  unfold HonestOpeningRows.circles at h1
  simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, h25, h26] at h1
  have hx := congrArg (fun p => wideEquiv.symm p.1) h1
  have hy := congrArg (fun p => wideEquiv.symm p.2) h1
  rw [hc0.1, hc1.1] at hx
  rw [hc0.2, hc1.2] at hy
  have hx' : (PVSim.Causal.circleSample4 false ans0).1 = (PVSim.Causal.circleSample4 true ans1).1 :=
    MRep.injective ((algebraMap MF FieldInstance54.WideE).injective hx)
  have hy' : (PVSim.Causal.circleSample4 false ans0).2 = (PVSim.Causal.circleSample4 true ans1).2 :=
    MRep.injective ((algebraMap MF FieldInstance54.WideE).injective hy)
  exact Prod.ext hx' hy'

/-! ## 2. All 7 Opening Functional Rows (`HonestOpeningRows.rows` = `PTOP.LateRowsPivot.rawVector`) -/

private theorem rowNat_eq_rowS2 (i : Fin 1024) :
    AspisR1.rowNat i.val = (LibraW6.rowS2 i).val := by
  revert i; decide +kernel

private theorem row0_eq_rawVector (i : Fin 1024) :
    (if AspisR1.row i ∈ R0P.copyInactiveRows then (1 : WideExact) else 0) =
    wideEquiv (Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order
      (PTOP.LateRowsPivot.inactiveLAt modelPivot pvG.inactive) i)) := by
  unfold PTOP.LateRowsPivot.rawVector PTOP.LateRowsPivot.inactiveLAt
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hord : pvG.order i = PTOP.TracePhysP.physEquiv (LibraW6.rowS2 i) := by
    rw [pvG_order_eq, s2Row_eq_rowS2]
  have hrow : AspisR1.row i = LibraW6.rowS2 i := Fin.ext (rowNat_eq_rowS2 i)
  rw [hord, hrow]
  by_cases hmem : LibraW6.rowS2 i ∈ R0P.copyInactiveRows
  · rw [if_pos hmem]
    have hmem_all : PTOP.TracePhysP.physEquiv (LibraW6.rowS2 i) ∈ PTOP.LinkModelPivot.allInactive modelPivot pvG := by
      rw [mem_allInactive_pvG_iff]
      simp only [R0P.copyInactiveRows, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hmem
    unfold PTOP.LinkModelPivot.allInactive at hmem_all
    rw [Finset.mem_insert] at hmem_all
    rcases hmem_all with hpiv | hinact
    · rw [hpiv, Pi.single_eq_same]
      rw [Finset.sum_eq_zero (fun j hj => Pi.single_eq_of_ne (by intro heq; rw [heq] at hj; exact pvPivot_not_mem_inactive hj) _),
        add_zero, map_one, map_one]
    · have hne : PTOP.TracePhysP.physEquiv (LibraW6.rowS2 i) ≠ modelPivot := by
        intro heq; rw [heq] at hinact; exact pvPivot_not_mem_inactive hinact
      rw [Pi.single_eq_of_ne (Ne.symm hne), zero_add]
      rw [Finset.sum_eq_single (PTOP.TracePhysP.physEquiv (LibraW6.rowS2 i))]
      · rw [Pi.single_eq_same, map_one, map_one]
      · intro j _ hj; exact Pi.single_eq_of_ne hj _
      · intro h; exact absurd hinact h
  · rw [if_neg hmem]
    have hnot_all : PTOP.TracePhysP.physEquiv (LibraW6.rowS2 i) ∉ PTOP.LinkModelPivot.allInactive modelPivot pvG := by
      rw [mem_allInactive_pvG_iff]
      intro hna
      apply hmem
      simp only [R0P.copyInactiveRows, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hna
    unfold PTOP.LinkModelPivot.allInactive at hnot_all
    rw [Finset.mem_insert, not_or] at hnot_all
    rw [Pi.single_eq_of_ne (Ne.symm hnot_all.1), zero_add]
    rw [Finset.sum_eq_zero (fun j hj => Pi.single_eq_of_ne (by intro heq; rw [heq] at hj; exact hnot_all.2 hj) _),
      map_zero, map_zero]

private theorem row_mle_eq_rawVector (p : Fin 10 → PTOP.Satisfier.F) (i : Fin 1024) :
    AspisR1.tensorPoint (fun k => wideEquiv (Native.embedding (p k))) i =
      wideEquiv (Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order
        (PTOP.EarlyRows.mleL (List.ofFn p)) i)) := by
  rw [← AspisR1.rowPoint_eq_tensorPoint]
  unfold AspisR1.rowPoint PTOP.LateRowsPivot.rawVector PTOP.EarlyRows.mleL
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  unfold PTOP.EarlyRows.mle
  rw [Finset.sum_eq_single (pvG.order i)]
  · rw [Pi.single_eq_same, mul_one, map_prod, map_prod]
    have hord : pvG.order i = PTOP.TracePhysP.physEquiv (LibraW6.rowS2 i) := by
      rw [pvG_order_eq, s2Row_eq_rowS2]
    rw [hord]
    -- Reindex `b : Fin 10` ↔ `⟨9 - b.val, _⟩ : Fin 10`
    let rev : _root_.Equiv (Fin 10) (Fin 10) :=
      { toFun := fun b => ⟨9 - b.val, by omega⟩
        invFun := fun b => ⟨9 - b.val, by omega⟩
        left_inv := fun b => Fin.ext (by dsimp; omega)
        right_inv := fun b => Fin.ext (by dsimp; omega) }
    rw [Fintype.prod_equiv rev
      (fun b : Fin 10 =>
        if AspisR1.rowNat i.val / 2 ^ b.val % 2 = 0 then 1 - wideEquiv (Native.embedding (p ⟨9 - b.val, by omega⟩))
        else wideEquiv (Native.embedding (p ⟨9 - b.val, by omega⟩)))
      (fun c : Fin 10 =>
        wideEquiv (Native.embedding
          (if PTOP.TracePhysP.physEquiv (LibraW6.rowS2 i) c = true then (List.ofFn p).getD c.val 0
           else 1 - (List.ofFn p).getD c.val 0))) (fun b => by
      change (if AspisR1.rowNat i.val / 2 ^ b.val % 2 = 0 then 1 - wideEquiv (Native.embedding (p ⟨9 - b.val, by omega⟩))
              else wideEquiv (Native.embedding (p ⟨9 - b.val, by omega⟩))) =
        wideEquiv (Native.embedding
          (if PTOP.TracePhysP.physEquiv (LibraW6.rowS2 i) ⟨9 - b.val, by omega⟩ = true then
            (List.ofFn p).getD (9 - b.val) 0
           else 1 - (List.ofFn p).getD (9 - b.val) 0))
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        show 9 - b.val < 10 by omega, ↓reduceDIte, Option.getD_some]
      have hrow_nat : AspisR1.rowNat i.val = (LibraW6.rowS2 i).val := rowNat_eq_rowS2 i
      have hbit : PTOP.TracePhysP.physEquiv (LibraW6.rowS2 i) ⟨9 - b.val, by omega⟩ =
          decide ((LibraW6.rowS2 i).val / 2 ^ b.val % 2 = 1) := by
        change (LibraW6.rowS2 i).val.testBit (9 - (9 - b.val)) = _
        rw [show 9 - (9 - b.val) = b.val by omega, Nat.testBit_eq_decide_div_mod_eq]
      rw [hrow_nat, hbit]
      by_cases hb : (LibraW6.rowS2 i).val / 2 ^ b.val % 2 = 0
      · simp [hb, map_sub, map_one]
      · have hb1 : (LibraW6.rowS2 i).val / 2 ^ b.val % 2 = 1 := by omega
        simp [hb, hb1])]
  · intro r _ hr; rw [Pi.single_eq_of_ne hr, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem row4_eq_rawVector (a8 a9 : PTOP.Satisfier.F) (i : Fin 1024) :
    R0P.SemSource.libraWeight
      (fun k : Fin 10 => if k.val = 8 then wideEquiv (Native.embedding a8)
                         else if k.val = 9 then wideEquiv (Native.embedding a9) else 0) i =
    wideEquiv (Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order
      (PTOP.EarlyRows.extraL (extraCoefficients pvG.order pvG.first) a8 a9) i)) := by
  unfold R0P.SemSource.libraWeight PTOP.LateRowsPivot.rawVector PTOP.EarlyRows.extraL extraCoefficients
  simp only [LinearMap.coe_mk, AddHom.coe_mk, PTOP.LateRowsPivot.coefficient, LinearEquiv.coe_mk,
    Equiv.coe_fn_mk, LinearEquiv.coe_toLinearMap]
  have h1 : ∀ k : Fin 28,
      (Pi.single (pvG.order i) (1 : PTOP.Satisfier.F) : Column PTOP.Satisfier.F 10) (pvG.order (pvG.first ⟨k.val, by omega⟩)) =
      if i.val = k.val then 1 else 0 := by
    intro k
    rw [pvG_first_eq]
    by_cases hik : i.val = k.val
    · have heq : (⟨k.val, by omega⟩ : Fin 1024) = i := Fin.ext hik.symm
      rw [heq, Pi.single_eq_same, if_pos hik]
    · have hne : pvG.order ⟨k.val, by omega⟩ ≠ pvG.order i := fun h =>
        hik (congrArg Fin.val (pvG.order.injective h)).symm
      rw [Pi.single_eq_of_ne hne, if_neg hik]
  have h2 : ∀ k : Fin 28,
      (Pi.single (pvG.order i) (1 : PTOP.Satisfier.F) : Column PTOP.Satisfier.F 10) (pvG.order (pvG.first ⟨28 + k.val, by omega⟩)) =
      if i.val = 28 + k.val then 1 else 0 := by
    intro k
    rw [pvG_first_eq]
    by_cases hik : i.val = 28 + k.val
    · have heq : (⟨28 + k.val, by omega⟩ : Fin 1024) = i := Fin.ext hik.symm
      rw [heq, Pi.single_eq_same, if_pos hik]
    · have hne : pvG.order ⟨28 + k.val, by omega⟩ ≠ pvG.order i := fun h =>
        hik (congrArg Fin.val (pvG.order.injective h)).symm
      rw [Pi.single_eq_of_ne hne, if_neg hik]
  simp only [h1, h2]
  by_cases hi28 : i.val < 28
  · rw [if_pos hi28]
    rw [Finset.sum_eq_single (⟨i.val, hi28⟩ : Fin 28)]
    · rw [if_pos rfl, if_neg (show i.val ≠ 28 + i.val by omega)]
      simp only [one_mul, zero_mul, add_zero, map_pow]
      rfl
    · intro k _ hk
      have hne1 : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
      have hne2 : i.val ≠ 28 + k.val := by omega
      rw [if_neg hne1, if_neg hne2]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases hi56 : i.val < 56
    · rw [if_neg hi28, if_pos hi56]
      rw [Finset.sum_eq_single (⟨i.val - 28, by omega⟩ : Fin 28)]
      · rw [if_neg (show i.val ≠ i.val - 28 by omega), if_pos (show i.val = 28 + (i.val - 28) by omega)]
        simp only [zero_mul, one_mul, zero_add, map_pow]
        rfl
      · intro k _ hk
        have hne1 : i.val ≠ k.val := by omega
        have hne2 : i.val ≠ 28 + k.val := fun h => hk (Fin.ext (by dsimp; omega))
        rw [if_neg hne1, if_neg hne2]; simp
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hi28, if_neg hi56]
      have hsum0 : ∑ k : Fin 28, ((if i.val = k.val then (1 : PTOP.Satisfier.F) else 0) * a8 ^ k.val +
          (if i.val = 28 + k.val then (1 : PTOP.Satisfier.F) else 0) * a9 ^ k.val) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        have hne1 : i.val ≠ k.val := by omega
        have hne2 : i.val ≠ 28 + k.val := by omega
        simp [hne1, hne2]
      rw [hsum0, map_zero, map_zero]

private theorem row_circle_eq_rawVector (cx cy : PTOP.Satisfier.F) (i : Fin 1024) :
    AspisR1.SelectedCircleWeightModel.circleWeight
      (wideEquiv (Native.embedding cx)) (wideEquiv (Native.embedding cy)) i.val =
    wideEquiv (Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order
      ((PTOP.LateRowsPivot.circleL cx cy).comp (PTOP.LateRowsPivot.coefficient pvG.order).toLinearMap) i)) := by
  set n := i.val / 4
  set k : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩
  have hi_eq : i.val = 4 * n + k.val := by
    have := i.isLt; simp [n, k]; omega
  rw [hi_eq, AspisR1.SelectedCircleWeightModel.circle_four]
  unfold PTOP.LateRowsPivot.rawVector
  simp only [LinearMap.comp_apply, PTOP.LateRowsPivot.coefficient,
    LinearEquiv.coe_mk, Equiv.coe_fn_mk, PTOP.LateRowsPivot.circleL, AddHom.coe_mk, LinearMap.coe_mk]
  have hsingle : (fun j : Fin 1024 => (Pi.single (pvG.order i) (1 : PTOP.Satisfier.F) : Column PTOP.Satisfier.F 10) (pvG.order j)) =
      Pi.single i 1 := by
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · rw [Pi.single_eq_of_ne (fun h => hji (pvG.order.injective h)), Pi.single_eq_of_ne hji]
  rw [hsingle]
  unfold PTOP.ProtocolRecords.circleEval PTOP.ProtocolRecords.circleChannels PTOP.ProtocolRecords.lineEval
  have hch : ∀ s : Fin 4,
      (∑ d : Fin 256, (Pi.single i (1 : PTOP.Satisfier.F) : Fin 1024 → PTOP.Satisfier.F)
        (PTOP.ProtocolRecords.wire d s) *
        PTOP.ProtocolRecords.lineBasis d.val (2 * cx * cx - 1)) =
      if k = s then PTOP.ProtocolRecords.lineBasis n (2 * cx * cx - 1) else 0 := by
    intro s
    have hwire : ∀ d : Fin 256,
        (Pi.single i (1 : PTOP.Satisfier.F) : Fin 1024 → PTOP.Satisfier.F)
          (PTOP.ProtocolRecords.wire d s) =
        if d.val = n ∧ s = k then 1 else 0 := by
      intro d
      unfold PTOP.ProtocolRecords.wire
      by_cases hds : d.val = n ∧ s = k
      · have hidx : (⟨4 * d.val + s.val, by omega⟩ : Fin 1024) = i :=
          Fin.ext (by dsimp; rw [hds.1, hds.2]; exact hi_eq.symm)
        rw [hidx, Pi.single_eq_same, if_pos hds]
      · have hidx : (⟨4 * d.val + s.val, by omega⟩ : Fin 1024) ≠ i := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp at hv
          apply hds
          constructor
          · omega
          · exact Fin.ext (by dsimp [k]; omega)
        rw [Pi.single_eq_of_ne hidx, if_neg hds]
    simp only [hwire]
    by_cases hks : k = s
    · subst hks
      rw [if_pos rfl, Finset.sum_eq_single (⟨n, by omega⟩ : Fin 256)]
      · simp
      · intro d _ hd
        have hne : d.val ≠ n := fun h => hd (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hks]
      apply Finset.sum_eq_zero
      intro d _
      have hne : s ≠ k := Ne.symm hks
      simp [hne]
  simp only [hch]
  have hlb : wideEquiv (Native.embedding (PTOP.ProtocolRecords.lineBasis n (2 * cx * cx - 1))) =
      AspisCircleTensorBinding.naturalLineValue
        (AspisCircleTensorBinding.doubledFactor (wideEquiv (Native.embedding cx)) 1) n := by
    rw [lineBasis_eq_naturalLineValue]
    have hmap : ∀ (m : Nat) (x : PTOP.Satisfier.F),
        wideEquiv (Native.embedding (AspisCircleTensorBinding.naturalLineValue x m)) =
          AspisCircleTensorBinding.naturalLineValue (wideEquiv (Native.embedding x)) m := by
      intro m x
      have hdb : ∀ b : Nat,
          wideEquiv (Native.embedding (AspisCircleTensorBinding.doubledFactor x b)) =
            AspisCircleTensorBinding.doubledFactor (wideEquiv (Native.embedding x)) b := by
        intro b
        induction b with
        | zero => rfl
        | succ b ih =>
          simp only [AspisCircleTensorBinding.doubledFactor, map_sub, map_mul, map_pow,
            map_one, map_ofNat, ih]
      unfold AspisCircleTensorBinding.naturalLineValue
      rw [map_prod, map_prod]
      apply Finset.prod_congr rfl
      intro b _
      exact hdb b
    rw [hmap]
    have h1 : wideEquiv (Native.embedding (2 * cx * cx - 1)) =
        AspisCircleTensorBinding.doubledFactor (wideEquiv (Native.embedding cx)) 1 := by
      simp only [AspisCircleTensorBinding.doubledFactor, map_sub, map_mul, map_one, map_ofNat]
      ring
    rw [h1]
  rw [← hlb]
  set L := wideEquiv (Native.embedding (PTOP.ProtocolRecords.lineBasis n (2 * cx * cx - 1)))
  set xW := wideEquiv (Native.embedding cx)
  set yW := wideEquiv (Native.embedding cy)
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    rcases k with ⟨v, hv⟩
    interval_cases v <;> simp [Fin.ext_iff]
  rcases hk_cases with hkv | hkv | hkv | hkv <;> rw [hkv] <;>
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one,
      map_add, map_mul, map_zero] <;>
    dsimp only [L, xW, yW] <;> ring

attribute [local irreducible] HonestOpeningRows.circles R0P.copyInactiveRows

private theorem vec7_0 {α : Type} (v0 v1 v2 v3 v4 v5 v6 : α) : ![v0, v1, v2, v3, v4, v5, v6] 0 = v0 := rfl
private theorem vec7_1 {α : Type} (v0 v1 v2 v3 v4 v5 v6 : α) : ![v0, v1, v2, v3, v4, v5, v6] 1 = v1 := rfl
private theorem vec7_2 {α : Type} (v0 v1 v2 v3 v4 v5 v6 : α) : ![v0, v1, v2, v3, v4, v5, v6] 2 = v2 := rfl
private theorem vec7_3 {α : Type} (v0 v1 v2 v3 v4 v5 v6 : α) : ![v0, v1, v2, v3, v4, v5, v6] 3 = v3 := rfl
private theorem vec7_4 {α : Type} (v0 v1 v2 v3 v4 v5 v6 : α) : ![v0, v1, v2, v3, v4, v5, v6] 4 = v4 := rfl
private theorem vec7_5 {α : Type} (v0 v1 v2 v3 v4 v5 v6 : α) : ![v0, v1, v2, v3, v4, v5, v6] 5 = v5 := rfl
private theorem vec7_6 {α : Type} (v0 v1 v2 v3 v4 v5 v6 : α) : ![v0, v1, v2, v3, v4, v5, v6] 6 = v6 := rfl

private theorem honestOpeningRows_val (cs : List LowWide) (z0 z1 : WideExact) (j : Fin 7) (i : Fin 1024) :
    (HonestOpeningRows.rows cs z0 z1 j i).val =
      SelectedOpeningFunctionals.rows (cs.map Subtype.val) (HonestOpeningRows.circles z0 z1) j i := rfl

/-- **Stage 17b — All 7 Opening Functional Rows Equality**:
Every entry `(j, i)` of G32's `HonestOpeningRows.rows cs z0 z1` equals PVSim's
`wideEquiv (Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order (PTOP.LateRowsPivot.functionals ...) i))`! -/
theorem honestOpeningRows_eq_rawVector
    (cs : List LowWide)
    (z0 z1 : WideExact) (alpha : Fin 10 → PTOP.Satisfier.F) (zx zy : Fin 2 → PTOP.Satisfier.F)
    (halpha : ∀ k : Fin 10,
      SelectedOpeningFunctionals.alpha (cs.map Subtype.val) k =
        wideEquiv (Native.embedding (alpha k)))
    (hz0x : (HonestOpeningRows.circles z0 z1 0).val.1 = wideEquiv (Native.embedding (zx 0)))
    (hz0y : (HonestOpeningRows.circles z0 z1 0).val.2 = wideEquiv (Native.embedding (zy 0)))
    (hz1x : (HonestOpeningRows.circles z0 z1 1).val.1 = wideEquiv (Native.embedding (zx 1)))
    (hz1y : (HonestOpeningRows.circles z0 z1 1).val.2 = wideEquiv (Native.embedding (zy 1)))
    (j : Fin 7) (i : Fin 1024) :
    (HonestOpeningRows.rows cs z0 z1 j i).val =
      wideEquiv (Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order
        (PTOP.LateRowsPivot.functionals pvG.order pvG.first modelPivot pvG.inactive alpha pvG.shift zx zy j) i)) := by
  have ha_fun : SelectedOpeningFunctionals.alpha (cs.map Subtype.val) =
      fun k => wideEquiv (Native.embedding (alpha k)) := funext halpha
  rw [honestOpeningRows_val]
  unfold SelectedOpeningFunctionals.rows SemanticOpening.rows
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
    rcases j with ⟨v, hv⟩
    interval_cases v <;> simp [Fin.ext_iff]
  rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [vec7_0, AspisR1.coeffWeight_indicator_eq_rowIndicator]
    exact row0_eq_rawVector i
  · rw [vec7_1]
    change AspisR1.tensorPoint (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) i =
      wideEquiv (Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order
        (PTOP.EarlyRows.mleL (List.ofFn alpha)) i))
    rw [ha_fun]
    exact row_mle_eq_rawVector alpha i
  · rw [vec7_2]
    change AspisR1.tensorPoint (R0P.SemSource.successorPoint (SelectedOpeningFunctionals.alpha (cs.map Subtype.val))) i =
      wideEquiv (Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order
        (PTOP.EarlyRows.mleL (pvG.shift 0 (List.ofFn alpha))) i))
    have hsucc : R0P.SemSource.successorPoint (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) =
        fun k => wideEquiv (Native.embedding (R0P.SemSource.successorPoint alpha k)) := by
      funext k
      rw [ha_fun]
      exact (PointClaimsW7.map_pts (wideEquiv.toRingHom.comp Native.embedding) alpha 1 k).symm
    have hcl : pvG.shift 0 (List.ofFn alpha) = List.ofFn (R0P.SemSource.successorPoint alpha) := by
      rw [pvG_shift_eq]
      apply List.ext_getElem
      · simp [Native.shift]
      · intro m hm1 hm2
        simp only [Native.shift, ↓reduceIte, List.getElem_ofFn]
        congr 1; funext k
        change ((List.ofFn alpha)[k.val]?.getD 0) = alpha k
        rw [List.getElem?_ofFn, dite_eq_left k.isLt]; rfl
    rw [hsucc, hcl]
    exact row_mle_eq_rawVector (R0P.SemSource.successorPoint alpha) i
  · rw [vec7_3]
    change AspisR1.tensorPoint (R0P.SemSource.xor12Point (SelectedOpeningFunctionals.alpha (cs.map Subtype.val))) i =
      wideEquiv (Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order
        (PTOP.EarlyRows.mleL (pvG.shift 1 (List.ofFn alpha))) i))
    have hxor : R0P.SemSource.xor12Point (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) =
        fun k => wideEquiv (Native.embedding (R0P.SemSource.xor12Point alpha k)) := by
      funext k
      rw [ha_fun]
      exact (PointClaimsW7.map_pts (wideEquiv.toRingHom.comp Native.embedding) alpha 2 k).symm
    have hcl : pvG.shift 1 (List.ofFn alpha) = List.ofFn (R0P.SemSource.xor12Point alpha) := by
      rw [pvG_shift_eq]
      apply List.ext_getElem
      · simp [Native.shift]
      · intro m hm1 hm2
        simp only [Native.shift, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, List.getElem_ofFn]
        congr 1; funext k
        change ((List.ofFn alpha)[k.val]?.getD 0) = alpha k
        rw [List.getElem?_ofFn, dite_eq_left k.isLt]; rfl
    rw [hxor, hcl]
    exact row_mle_eq_rawVector (R0P.SemSource.xor12Point alpha) i
  · rw [vec7_4]
    change R0P.SemSource.libraWeight (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) i =
      wideEquiv (Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order
        (PTOP.EarlyRows.extraL (extraCoefficients pvG.order pvG.first)
          ((List.ofFn alpha).getD 8 0) ((List.ofFn alpha).getD 9 0)) i))
    have h8 : (List.ofFn alpha).getD 8 0 = alpha 8 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by decide)]; rfl
    have h9 : (List.ofFn alpha).getD 9 0 = alpha 9 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by decide)]; rfl
    have hlib : R0P.SemSource.libraWeight (SelectedOpeningFunctionals.alpha (cs.map Subtype.val)) i =
        R0P.SemSource.libraWeight (fun k : Fin 10 =>
          if k.val = 8 then wideEquiv (Native.embedding (alpha 8))
          else if k.val = 9 then wideEquiv (Native.embedding (alpha 9)) else 0) i := by
      unfold R0P.SemSource.libraWeight
      rw [halpha 8, halpha 9]
      simp
    rw [hlib, h8, h9]
    exact row4_eq_rawVector (alpha 8) (alpha 9) i
  · rw [vec7_5]
    change AspisR1.SelectedCircleWeightModel.circleWeight (HonestOpeningRows.circles z0 z1 0).val.1
        (HonestOpeningRows.circles z0 z1 0).val.2 i.val =
      wideEquiv (Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order
        ((PTOP.LateRowsPivot.circleL (zx 0) (zy 0)).comp
          (PTOP.LateRowsPivot.coefficient pvG.order).toLinearMap) i))
    rw [hz0x, hz0y]
    exact row_circle_eq_rawVector (zx 0) (zy 0) i
  · rw [vec7_6]
    change AspisR1.SelectedCircleWeightModel.circleWeight (HonestOpeningRows.circles z0 z1 1).val.1
        (HonestOpeningRows.circles z0 z1 1).val.2 i.val =
      wideEquiv (Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order
        ((PTOP.LateRowsPivot.circleL (zx 1) (zy 1)).comp
          (PTOP.LateRowsPivot.coefficient pvG.order).toLinearMap) i))
    rw [hz1x, hz1y]
    exact row_circle_eq_rawVector (zx 1) (zy 1) i

end CpAlign
end
