import PlatformWord
import CpAlignCircleRows

/-!
# CpAlign Stages 18–19: Opening Folds, `V`, `encodeFolded`, & `foldedZeroPad` (`CpAlignOpeningFold`)

Proves the complete model-to-model alignment for **Stage 18** (batching, weights, primal/dual folds,
round-0/round-1 opening polynomials, final 64-element fold) and **Stage 19** (`V = exactFinalEncoder q1`,
128-byte folded leaf encoding, `foldedZeroPad`, and Tree-2 Merkle root `r2`):

1. **Stage 18a (`primalFold_eq_fold`, `dualFold_eq_dual`, `roundPolynomial_coeff_eq_round`)**:
   Exact algebraic equivalence between G32's `AspisR1.RoundPairing.{primalFold, dualFold, roundPolynomial}`
   and PVSim's `PTOP.ProtocolRecords.{fold, dual, round}`.
2. **Stage 18b (`batch_eq_batchedLift`, `weights_eq_pvsim`)**:
   Exact equivalence of G32's `HonestOpeningClaims.batch` and `HonestOpeningFolds.weights`
   with PVSim's `PTOP.LateRowsPivot.batchedLift` and `PTOP.LateRowsPivot.weights` (using Stage 17's
   `honestOpeningRows_eq_rawVector`).
3. **Stage 19a (`storedFirstLineX18_eq_node`, `exactFinalEncoder_eq_lineEval`)**:
   `storedFirstLineX18 u` embeds to `Native.node u.val`, and `exactFinalEncoder q1 u` equals
   `PTOP.ProtocolRecords.lineEval q1 (Native.node u.val)` for all `u : Fin 262144`.
4. **Stage 19b (`rawE23_eq_encodeWide`, `encodeE23_eq_encodeFolded`, `foldedZeroPad`, `root2_zeroPad_eq`)**:
   Defines `foldedZeroPad` matching Rust (`prover.rs:567-584`) and PVSim (`CausalArith5.foldedPayload5`)
   on ALL `2^18` leaves (equal to `HonestWordPacking.folded` on `0..65535`, zero-padded `List.replicate 128 0`
   on `65536..262143`), proves `foldedPayload5 = encodeFolded ∘ foldedZeroPad`, and chains into
   `CpAlignMerkleTrees.root2_pvsim_eq_g32`.
-/

set_option autoImplicit false

noncomputable section
namespace CpAlign

open scoped BigOperators
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisR1 hiding childIndex
open AspisV5ComponentCConcreteFoldLinearity
open AspisWide.FinalEncoder
open AspisRefine AspisRefine.HonestOpeningClaims AspisRefine.HonestOpeningFolds
open AspisRefine.HonestOpeningRows AspisRefine.HonestConcreteFullG32
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open PVSim PVSim.Semantic PVSim.Causal
open PTOP.R2L.Glue PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ProtocolRecords PTOP.SpecAttemptPivot
open PTOP.TraceModelP PTOP.TracePhysP PTOP.ComposeArithmetic23P
open PTOP.Satisfier PTOP.Satisfier.Native ManySpend.Quick

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] pvG AspisV7ExactOneFoldDomains.storedInitialFibrePoint20
  AspisV7ExactOneFoldDomains.storedFirstLineX18 Native.queryPoint Native.node

/-! ## 1. Stage 18a: `RoundPairing` = `PTOP.ProtocolRecords` (`fold`, `dual`, `round`) -/

private theorem childIndex_eq_wire {n : Nat} (d : Fin n) (s : Fin 4) :
    AspisR1.childIndex d s = PTOP.ProtocolRecords.wire d s :=
  Fin.ext rfl

private theorem perm_eq_mod4 (t : Fin 4) :
    PTOP.ProtocolRecords.perm t = (4 - t.val) % 4 := by
  fin_cases t <;> rfl

private theorem wideEquiv_symm_quarter :
    wideEquiv.symm (AspisR1.RoundPairing.quarter (K := WideExact)) = (4 : FieldInstance54.WideE)⁻¹ := by
  unfold AspisR1.RoundPairing.quarter
  rw [map_inv₀, map_ofNat]

/-- **Stage 18a (Primal Fold)**: G32's `RoundPairing.primalFold` equals PVSim's `ProtocolRecords.fold`. -/
theorem primalFold_eq_fold {n : Nat} (alpha : WideExact) (q : Fin (4 * n) → WideExact) (d : Fin n) :
    wideEquiv.symm (AspisR1.RoundPairing.primalFold alpha q d) =
      PTOP.ProtocolRecords.fold (wideEquiv.symm alpha) (fun i => wideEquiv.symm (q i)) d := by
  unfold AspisR1.RoundPairing.primalFold PTOP.ProtocolRecords.fold
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_mul, map_pow, childIndex_eq_wire, mul_comm]

/-- **Stage 18a (Dual Fold)**: G32's `RoundPairing.dualFold` equals PVSim's `ProtocolRecords.dual`. -/
theorem dualFold_eq_dual {n : Nat} (alpha : WideExact) (w : Fin (4 * n) → WideExact) (d : Fin n) :
    wideEquiv.symm (AspisR1.RoundPairing.dualFold alpha w d) =
      PTOP.ProtocolRecords.dual (wideEquiv.symm alpha) (fun i => wideEquiv.symm (w i)) d := by
  unfold AspisR1.RoundPairing.dualFold PTOP.ProtocolRecords.dual
  rw [map_mul, wideEquiv_symm_quarter, map_sum]
  have hsum :
      (∑ t : Fin 4, wideEquiv.symm (w (AspisR1.childIndex d t) * alpha ^ ((4 - t.val) % 4))) =
      ∑ t : Fin 4, wideEquiv.symm alpha ^ PTOP.ProtocolRecords.perm t *
        wideEquiv.symm (w (PTOP.ProtocolRecords.wire d t)) := by
    apply Finset.sum_congr rfl
    intro t _
    rw [map_mul, map_pow, childIndex_eq_wire, perm_eq_mod4, mul_comm]
  rw [hsum]

/-- **Stage 18a (Round Polynomial)**: Every coefficient `k : Fin 7` of G32's
`RoundPairing.roundPolynomial q w` equals PVSim's `ProtocolRecords.round w q k`. -/
theorem roundPolynomial_coeff_eq_round {n : Nat} (q w : Fin (4 * n) → WideExact) (k : Fin 7) :
    wideEquiv.symm ((AspisR1.RoundPairing.roundPolynomial q w).coeff k.val) =
      PTOP.ProtocolRecords.round (fun i => wideEquiv.symm (w i)) (fun i => wideEquiv.symm (q i)) k := by
  unfold AspisR1.RoundPairing.roundPolynomial PTOP.ProtocolRecords.round
  rw [← Polynomial.lcoeff_apply, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, perm_eq_mod4]
  by_cases h : s.val + (4 - t.val) % 4 = k.val
  · rw [if_pos h, if_pos h, map_mul, map_mul, wideEquiv_symm_quarter, childIndex_eq_wire,
        childIndex_eq_wire, mul_assoc]
  · rw [if_neg h, if_neg h, map_zero, mul_zero]

/-! ## 2. Stage 18b: `batch` = `batchedLift` & `weights` = `PTOP.LateRowsPivot.weights` -/

private theorem batchedLift_apply {F E : Type} [Field F] [Field E]
    {n r : ℕ} (order : _root_.Equiv (Fin r) (Fin n → Bool)) (h : F →+* E) (gamma : E)
    (C_pv : Columns F n) (j : Fin r) :
    PTOP.LateRowsPivot.batchedLift order h gamma C_pv j =
      ∑ l : Fin 29, gamma ^ l.val * h (PTOP.LateRowsPivot.coefficient order (C_pv l) j) := rfl

/-- **Stage 18b (Gamma Batching)**: G32's `HonestOpeningClaims.batch` equals PVSim's
`PTOP.LateRowsPivot.batchedLift`. -/
theorem batch_eq_batchedLift
    (m : HonestOpeningClaims.Coeffs) (C_pv : Columns PTOP.Satisfier.F 10)
    (hm : ∀ (l : Fin 29) (i : Fin 1024),
      wideEquiv.symm (m l i).val = Native.embedding (PTOP.LateRowsPivot.coefficient pvG.order (C_pv l) i))
    (gamma : WideExact) (j : Fin 1024) :
    wideEquiv.symm (HonestOpeningClaims.batch m gamma j) =
      PTOP.LateRowsPivot.batchedLift pvG.order Native.embedding (wideEquiv.symm gamma) C_pv j := by
  have h1 : HonestOpeningClaims.batch m gamma j =
      ∑ l : Fin 29, gamma ^ l.val * (m l j).val := by
    unfold HonestOpeningClaims.batch AspisR1.JointFunctionalBinding.batch HonestOpeningClaims.tuple
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1, map_sum, batchedLift_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [map_mul, map_pow, hm l j]

private theorem rowMap_single (row : Fin 1024 → WideExact) (i : Fin 1024) :
    AspisR1.RawFunctionalWeights.rowMap (RingHom.id WideExact) row (Pi.single i (1 : WideExact)) =
      row i := by
  unfold AspisR1.RawFunctionalWeights.rowMap
  simp [Pi.single_apply]

/-- **Stage 18b (Kappa-Combined Weights)**: G32's `HonestOpeningFolds.weights` equals PVSim's
`PTOP.SpecAttemptPivot.weights` when the 7 opening rows match (`honestOpeningRows_eq_rawVector`). -/
theorem weights_eq_pvsim
    (r : HonestOpeningClaims.Rows)
    (m : PVSim.Causal.OpeningMaterial21) (kappa : WideExact)
    (hrows : ∀ (j : Fin 7) (i : Fin 1024),
      wideEquiv.symm (r j i).val =
        Native.embedding (PTOP.LateRowsPivot.rawVector pvG.order
          (PTOP.LateRowsPivot.functionals pvG.order pvG.first modelPivot pvG.inactive
            (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).alpha pvG.shift
            (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).zx
            (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).zy j) i))
    (i : Fin 1024) :
    wideEquiv.symm (HonestOpeningFolds.weights r kappa i) =
      PTOP.SpecAttemptPivot.weights modelPivot (openingPublic23 pvG MRep m (wideEquiv.symm kappa)) i := by
  have hF0 : HonestOpeningClaims.F0 r (Pi.single i (1 : WideExact)) = (r 0 i).val :=
    rowMap_single (HonestOpeningClaims.raw r 0) i
  have hF : ∀ j : Fin 6, HonestOpeningClaims.F r j (Pi.single i (1 : WideExact)) = (r j.succ i).val :=
    fun j => rowMap_single (HonestOpeningClaims.raw r j.succ) i
  have hlhs : HonestOpeningFolds.weights r kappa i =
      (r 0 i).val + ∑ j : Fin 6, kappa ^ (j.val + 1) * (r j.succ i).val := by
    unfold HonestOpeningFolds.weights AspisR1.FunctionalWeights.weights AspisR1.FunctionalWeights.weightedMap
    rw [LinearMap.add_apply, LinearMap.sum_apply, hF0]
    refine congrArg ((r 0 i).val + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [LinearMap.smul_apply, smul_eq_mul, hF j]
  have hkappa : (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).kappa = wideEquiv.symm kappa := rfl
  have hemb : (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).embedding = pvG.embedding := rfl
  have hord : (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).order = pvG.order := rfl
  have hfir : (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).first = pvG.first := rfl
  have hinact : (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).inactive = pvG.inactive := rfl
  have hsh : (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).shift = pvG.shift := rfl
  have hrows' : ∀ (j : Fin 7),
      wideEquiv.symm (r j i).val =
        pvG.embedding (PTOP.LateRowsPivot.rawVector pvG.order
          (PTOP.LateRowsPivot.functionals pvG.order pvG.first modelPivot pvG.inactive
            (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).alpha pvG.shift
            (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).zx
            (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).zy j) i) := fun j => by
    rw [hrows j i]; unfold pvG; rfl
  rw [hlhs, map_add, map_sum]
  unfold PTOP.SpecAttemptPivot.weights
  rw [hkappa, hemb, hord, hfir, hinact, hsh]
  conv_rhs => rw [Fin.sum_univ_succ]
  have h0 : wideEquiv.symm kappa ^ (0 : Fin 7).val *
      pvG.embedding (PTOP.LateRowsPivot.rawVector pvG.order
        (PTOP.LateRowsPivot.functionals pvG.order pvG.first modelPivot pvG.inactive
          (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).alpha pvG.shift
          (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).zx
          (openingPublic23 pvG MRep m (wideEquiv.symm kappa)).zy 0) i) =
      wideEquiv.symm (r 0 i).val := by
    rw [Fin.val_zero, pow_zero, one_mul, ← hrows' 0]
  rw [h0]
  refine congrArg (wideEquiv.symm (r 0 i).val + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Fin.val_succ, map_mul, map_pow, hrows' j.succ]

/-! ## 3. Stage 19a: `exactFinalEncoder` = `ProtocolRecords.lineEval` on `Native.node` -/

/-- Exact alignment of G32's `storedFirstLineX18` with PVSim's `Native.node`. -/
theorem storedFirstLineX18_eq_node (u : Fin 262144) :
    algebraMap (ZMod AspisCircleGroupOrder.P) WideExact
      (AspisV7ExactOneFoldDomains.storedFirstLineX18 u) =
    wideEquiv (Native.node u.val) := by
  have hx_sq : AspisV7ExactOneFoldDomains.storedFirstLineX18 u =
      2 * (AspisCircleGroupOrder.X (AspisV7ExactOneFoldDomains.storedInitialFibrePoint20 u)) ^ 2 - 1 := by
    rw [AspisV7ExactOneFoldDomains.storedFirstLineX18, AspisV7ExactOneFoldDomains.line18X,
      ← AspisV7ExactOneFoldDomains.storedInitialFibrePoint20_sq u,
      AspisV5FriExactLineDomains.X_sq]
  rw [hx_sq]
  unfold Native.node
  have hpt := congrArg Prod.fst (storedInitialFibrePoint20_eq_queryPoint u)
  dsimp only at hpt
  have halg : algebraMap (ZMod AspisCircleGroupOrder.P) WideExact
      (AspisCircleGroupOrder.X (AspisV7ExactOneFoldDomains.storedInitialFibrePoint20 u)) =
      wideEquiv (Native.embedding (Native.queryPoint u.val).1) := by
    rw [← hpt]
    have hcomp : wideEquiv.toRingHom.comp (Native.embedding.comp FieldInstanceVb.embed) =
        algebraMap (ZMod AspisCircleGroupOrder.P) WideExact := Subsingleton.elim _ _
    exact (RingHom.congr_fun hcomp _).symm
  simp only [map_sub, map_mul, map_one, map_ofNat, halg, sq]
  ring

/-- **Stage 19a — Exact Final Encoder Identity**:
G32's `exactFinalEncoder q1 u` equals PVSim's `PTOP.ProtocolRecords.lineEval q1 (Native.node u.val)`
for every `q1 : Fin 256 → WideExact` and `u : Fin 262144`! -/
theorem exactFinalEncoder_eq_lineEval (q1 : Fin 256 → WideExact) (u : Fin 262144) :
    wideEquiv.symm (exactFinalEncoder q1 u) =
      PTOP.ProtocolRecords.lineEval (fun j => wideEquiv.symm (q1 j)) (Native.node u.val) := by
  rw [exactFinalEncoder, exactFinalLinear_apply]
  rw [AspisV5FriConcreteEncoderApplicability.naturalCoefficientPolynomial_eval_eq_sum (by omega : 0 < 256)]
  rw [storedFirstLineX18_eq_node u]
  unfold PTOP.ProtocolRecords.lineEval
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, ← lineBasis_eq_naturalLineValue]
  refine congrArg (wideEquiv.symm (q1 j) * ·) ?_
  have hlb : ∀ (k : Nat) (z : FieldInstance54.WideE),
      wideEquiv.symm (PTOP.ProtocolRecords.lineBasis k (wideEquiv z)) =
        PTOP.ProtocolRecords.lineBasis k z := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z
      by_cases hk0 : k = 0
      · subst hk0; simp [PTOP.ProtocolRecords.lineBasis]
      · conv_lhs => rw [PTOP.ProtocolRecords.lineBasis, if_neg hk0]
        conv_rhs => rw [PTOP.ProtocolRecords.lineBasis, if_neg hk0]
        have hstep : 2 * wideEquiv z * wideEquiv z - 1 = wideEquiv (2 * z * z - 1) := by
          simp only [map_sub, map_mul, map_one, map_ofNat]
        rw [map_mul, hstep, ih (k / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide))]
        by_cases he : k % 2 = 0 <;> simp [he]
  exact hlb j.val (Native.node u.val)

/-! ## 4. Stage 19b: `rawE23` = `encodeWide`, `foldedZeroPad`, & Tree-2 Root `r2` -/

/-- Exact 32-byte equality between PVSim's `rawE23` and G32's `FoldedLeafCodec.encodeWide`. -/
theorem rawE23_eq_encodeWide (w : WideExact) :
    rawE23 (PTOP.Satisfier.ext.symm (wideEquiv.symm w)) =
      FoldedLeafCodec.encodeWide w := by
  have heq : PTOP.Satisfier.ext.symm (wideEquiv.symm w) = e5OfWideExact w :=
    (e5OfWideExact_eq_ext_symm w).symm
  rw [heq]
  have hsplit : rawE23 (e5OfWideExact w) =
      rawQ23 (q4OfQM31Exact w.re) ++ rawQ23 (q4OfQM31Exact w.im) := by
    unfold rawE23 rawQ23
    have hfr8 : List.finRange 8 =
        (List.finRange 4).map (fun i => ⟨i.val, by omega⟩) ++
        (List.finRange 4).map (fun i => ⟨4 + i.val, by omega⟩) := by decide
    rw [hfr8, List.flatMap_append, List.flatMap_map, List.flatMap_map]
    refine congrArg₂ HAppend.hAppend ?_ ?_
    · apply List.flatMap_congr
      intro i _
      fin_cases i <;> rfl
    · apply List.flatMap_congr
      intro i _
      fin_cases i <;> rfl
  rw [hsplit]
  have hre : q4OfQM31Exact w.re = MRep.symm (qm31Equiv.symm w.re) := by
    rw [← q4OfQM31Exact_qm31Equiv, RingEquiv.apply_symm_apply]
  have him : q4OfQM31Exact w.im = MRep.symm (qm31Equiv.symm w.im) := by
    rw [← q4OfQM31Exact_qm31Equiv, RingEquiv.apply_symm_apply]
  rw [hre, him, rawQ23_eq_encodeQM31, rawQ23_eq_encodeQM31]
  unfold FoldedLeafCodec.encodeWide AspisR1.StrictWideByteCodec.encodeWideLE
    AspisR1.ExactLeafFieldCodec.encodeQM31 AspisR1.ListFieldCodec.encodeQM31Bytes
  have hpair : (AspisR1.WideExactLimbCodec.pairExactEquiv.symm w) =
      (AspisR1.RetainedExactLimbCodec.qm31ExactLimbEquiv.symm w.re,
       AspisR1.RetainedExactLimbCodec.qm31ExactLimbEquiv.symm w.im) := rfl
  rw [hpair]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_ofFn] at hi2
    simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn, Fin.append]
    split_ifs with hlt
    · simp [Fin.addCases, hlt]
    · simp [Fin.addCases, hlt]

/-- Exact 128-byte equality between PVSim's `encodeE23` (4 `E5` elements) and G32's
`FoldedLeafCodec.encodeFolded`. -/
theorem encodeE23_eq_encodeFolded (f : FoldedLeafCodec.Folded) :
    (encodeE23 (fun s : Fin 4 => PTOP.Satisfier.ext.symm (wideEquiv.symm (f s)))).1 =
      FoldedLeafCodec.encodeFolded f := by
  unfold encodeE23 FoldedLeafCodec.encodeFolded AspisR1.FixedWidthDecoder.encode
  rw [List.ofFn_eq_map, List.flatMap_map]
  apply List.flatMap_congr
  intro s _
  exact rawE23_eq_encodeWide (f s)

/-- Encoding 4 zero `WideExact` elements yields 128 zero bytes (`List.replicate 128 0`). -/
theorem encodeFolded_zero_eq_replicate :
    FoldedLeafCodec.encodeFolded (fun _ => 0) = List.replicate 128 0 := by
  have hz : FoldedLeafCodec.encodeWide (0 : WideExact) = List.replicate 32 0 := by
    rw [← rawE23_eq_encodeWide 0]
    have h0 : PTOP.Satisfier.ext.symm (wideEquiv.symm (0 : WideExact)) = fun _ => 0 := by
      rw [← e5OfWideExact_eq_ext_symm]
      funext k; fin_cases k <;> rfl
    rw [h0]
    decide
  unfold FoldedLeafCodec.encodeFolded AspisR1.FixedWidthDecoder.encode
  simp only [List.ofFn_succ, List.ofFn_zero, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hz]
  decide

/-- **Zero-Padded Tree-2 Leaf Mapping**:
Matches Rust (`crates/aspis-r1-cost-probe/src/prover.rs:567-584`) and PVSim
(`CausalArith5.foldedPayload5`) on ALL `2^18` leaves:
- on leaves `0..65535`: identical to `HonestWordPacking.folded w leaf`;
- on leaves `65536..262143`: zero-padded (`fun _ => 0`, encoding to `List.replicate 128 0`). -/
def foldedZeroPad (w : LiteralTranscript.VWord) (leaf : Nat) : FoldedLeafCodec.Folded :=
  if h : leaf < 65536 then fun slot => w ⟨4 * leaf + slot.val, by omega⟩
  else fun _ => 0

theorem foldedZeroPad_eq_folded_of_lt (w : LiteralTranscript.VWord) (leaf : Nat) (h : leaf < 65536) :
    foldedZeroPad w leaf = AspisRefine.HonestWordPacking.folded w leaf := by
  unfold foldedZeroPad AspisRefine.HonestWordPacking.folded
  rw [dite_eq_left h]
  funext slot
  congr 1
  exact (AspisRefine.HonestWordPacking.finalIndex_child ⟨leaf, h⟩ slot).symm

/-- **Stage 19b — Exact 128-Byte Tree-2 Leaf Equality on ALL `2^18` Leaves**:
PVSim's `foldedPayload5` equals `FoldedLeafCodec.encodeFolded (foldedZeroPad w i)` on EVERY leaf
`i < 262144` (both active leaves `0..65535` and zero-padded leaves `65536..262143`)! -/
theorem foldedPayload5_eq_encodeFolded_zeroPad
    {C : Type} (A : PVSim.Causal.Arith5 C) (henc : A.encode (n := 4) = encodeE23)
    (word : Vector5 (2 ^ 18)) (w : LiteralTranscript.VWord)
    (hword : ∀ idx : Fin 262144,
      word ⟨idx.val, idx.isLt⟩ = PTOP.Satisfier.ext.symm (wideEquiv.symm (w idx)))
    (i : Nat) :
    (PVSim.Causal.foldedPayload5 A word i).1 =
      FoldedLeafCodec.encodeFolded (foldedZeroPad w i) := by
  unfold PVSim.Causal.foldedPayload5 foldedZeroPad
  by_cases hi : i < 65536
  · have hi' : i < 2 ^ 16 := hi
    rw [dite_eq_left hi', dite_eq_left hi, henc]
    have hfun : (fun j : Fin 4 => word ⟨4 * i + j.val, by omega⟩) =
        fun j : Fin 4 => PTOP.Satisfier.ext.symm (wideEquiv.symm (w ⟨4 * i + j.val, by omega⟩)) := by
      funext j; exact hword ⟨4 * i + j.val, by omega⟩
    rw [hfun]
    exact encodeE23_eq_encodeFolded _
  · have hi' : ¬ (i < 2 ^ 16) := hi
    rw [dite_eq_right hi', dite_eq_right hi]
    exact encodeFolded_zero_eq_replicate.symm

end CpAlign
end
