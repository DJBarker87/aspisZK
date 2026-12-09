import PlatformWord
import CpAlignSlicerPVSim
import CpAlignMerkleTrees
import AspisGeometryCircle

/-!
# CpAlign Stages 6–8: Circle Encoder, 480-B C1 Leaf, `r0`, `lambda`, & `chi` (`CpAlignC1Encode`)

Proves the complete model-to-model alignment for **Stage 6** (C1 leaf encoding) and immediately
chains into **Stage 7** (`CpAlignMerkleTrees`) and **Stage 8** (`CpAlignTranscript`):

1. **Bit-reversal & Circle Domain (`storedInitialCirclePoint20_eq_domain`)**:
   - `(reverseFin 18 u).val = Native.rev18 u.val` for all `u : Fin 262144`;
   - `storedInitialFibrePoint20 u` maps to `Native.queryPoint u.val`;
   - `storedInitialCirclePoint20 (childIndex u s)` maps to `Native.domain (4 * u.val + s.val)`.
2. **Polynomial Basis & Circle Evaluation (`circleEval_eq_exactInitialEncoder_qm31` / `_m31`)**:
   - `PTOP.ProtocolRecords.lineBasis k x = AspisCircleTensorBinding.naturalLineValue x k` for all `k, x`;
   - `exactInitialEncoder m (childIndex u s)` equals `circleEval` on `Native.domain (4 * u + s)`
     for both `QM31Exact` and `M31Exact` messages.
3. **S2 Permutation & Byte Codecs (`s2Row_eq_rowS2`, `le4_eq_encodeM31`, `rawQ23_eq_encodeQM31`)**:
   - `PTOP.ProtocolRecords.s2Row i = LibraW6.rowS2 i`;
   - `le (MRep.symm (embed a) 0).val 4 = encodeM31 a` and `rawQ23 (MRep.symm (qm31Equiv.symm q)) = encodeQM31 q`.
4. **Stage 6 (`c1Leaf23_eq_encodeC1`)**:
   Exact 480-byte equality between PVSim's `c1Leaf23 ... Native.domain` and G32's
   `MixedLeafEncoding.encodeC1 (HonestWordPacking.c1 (rustC1Word (mBaseOf C) (m28Of dCol)) u)`
   for every `u < 2^18`.
5. **Stage 7 (`root0_eq_of_slicerOfPVSim`)**: C1 Merkle root `r0_PV = r0_G32`.
   NOT proved in this module: the equality of the row-0/1 challenges (`lambda`, `chi`). It needs
   `root0_eq_of_slicerOfPVSim` fed into the `CpAlignTranscript` step lemmas and is a separate
   (open) assembly theorem.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CpAlign

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 hiding childIndex
open AspisRR.Repaired
open AspisR1.MixedLeafEncoding
open AspisCircleGroupOrder AspisCircleTensorBinding
open AspisV5ComponentCConcreteFoldLinearity AspisV5FriBitReverse
open AspisV5FriConcreteEncoderApplicability AspisV5FriInitialCircleEncoderIdentity
open AspisV7ExactOneFoldDomains AspisPool.AlgorithmicCircleDecoderV7 AspisWide.InitialEncoder
open AspisRefine AspisRefine.CompleteV2 AspisRefine.NonVacuityW12
open AspisRefine.G37 AspisRefine.TraceLink AspisRefine.IdentifyW6
open AspisRefine.PublicWitnessW14 AspisRefine.HonestProviderW15
open AspisRefine.OpeningRustW12 AspisRefine.HonestOpeningCausalW13
open AspisRefine.HonestOpeningCausalW14 AspisRefine.HonestConcreteAttemptW17
open AspisRefine.HonestConcreteFullG32 AspisRefine.HonestCausalProgsW17
open PVSim PVSim.Prelude PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ProtocolRecords
open PTOP.TraceModelP PTOP.TracePhysP PTOP.ComposeArithmetic23P PTOP.ComposeArithmetic24P
open PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close
open CpLink CpTrace

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal

/-! ## 1. Bit-Reversal & Circle Domain Alignment (`Native.domain` = `storedInitialCirclePoint20`) -/

private theorem reverseBits_eq_sum_testBit (k v : Nat) :
    reverseBits k v = ∑ i : Fin k, if v.testBit i.val then 2 ^ (k - 1 - i.val) else 0 := by
  induction k generalizing v with
  | zero => simp [reverseBits]
  | succ m ih =>
    rw [reverseBits, ih (v / 2), Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    congr 1
    · rw [Nat.testBit_zero]
      by_cases hmod : v % 2 = 1
      · simp [hmod]
      · have h0 : v % 2 = 0 := by omega
        simp [h0]
    · apply Finset.sum_congr rfl
      intro i _
      rw [Nat.testBit_succ, Nat.sub_sub, Nat.add_comm 1]

theorem reverseFin18_eq_rev18 (u : Fin 262144) :
    (reverseFin 18 u).val = Native.rev18 u.val := by
  change reverseBits 18 u.val = Native.rev18 u.val
  exact reverseBits_eq_sum_testBit 18 u.val

private def nativeCircleGen : FieldInstance54.CM31 := ⟨2, 1268011823⟩

private theorem nativeCircleGen_pow_eq_circlePower (n : Nat) :
    nativeCircleGen ^ (1024 + 4096 * Native.rev18 n) = Native.circlePower n := rfl

private theorem circleCM_g_eq :
    AspisRefine.circleCM AspisCircleGroupOrder.g = cm31Equiv nativeCircleGen := by
  rw [AspisRefine.circleCM_generator]
  rfl

attribute [local irreducible] nativeCircleGen Native.circlePower

private theorem circleCM_zpow_nat (n : Nat) :
    AspisRefine.circleCM (AspisCircleGroupOrder.g ^ (n : Int)) =
      cm31Equiv (nativeCircleGen ^ n) := by
  rw [zpow_natCast]
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, AspisRefine.circleCM_one, map_one]
  | succ m ih =>
    rw [pow_succ, pow_succ, AspisRefine.circleCM_mul, ih, circleCM_g_eq, map_mul]

/-- Exact alignment of the `2^18` stored circle fibre base points (`storedInitialFibrePoint20` =
`Native.queryPoint`). -/
theorem storedInitialFibrePoint20_eq_queryPoint (u : Fin 262144) :
    (FieldInstanceVb.embed (AspisCircleGroupOrder.X (storedInitialFibrePoint20 u)),
     FieldInstanceVb.embed (storedInitialFibrePoint20 u).1.2) =
      Native.queryPoint u.val := by
  have hexp : AspisV6EncoderDistance.initialCircleExponent
      (storedInitialNaturalIndex20 (childIndex u 0)) =
      ((1024 + 4096 * Native.rev18 u.val : Nat) : Int) := by
    unfold AspisV6EncoderDistance.initialCircleExponent
    rw [storedInitialNaturalIndex20_child_zero, reverseFin18_eq_rev18 u]
    push_cast; ring
  have hcm : AspisRefine.circleCM (storedInitialFibrePoint20 u) =
      cm31Equiv (Native.circlePower u.val) := by
    rw [storedInitialFibrePoint20_eq_zpow, hexp, ← nativeCircleGen_pow_eq_circlePower u.val]
    exact circleCM_zpow_nat (1024 + 4096 * Native.rev18 u.val)
  have hre : (AspisRefine.circleCM (storedInitialFibrePoint20 u)).re =
      (cm31Equiv (Native.circlePower u.val)).re := congrArg QuadraticAlgebra.re hcm
  have him : (AspisRefine.circleCM (storedInitialFibrePoint20 u)).im =
      (cm31Equiv (Native.circlePower u.val)).im := congrArg QuadraticAlgebra.im hcm
  have hx : AspisCircleGroupOrder.X (storedInitialFibrePoint20 u) =
      (Native.circlePower u.val).re := hre
  have hy : (storedInitialFibrePoint20 u).1.2 =
      (Native.circlePower u.val).im := him
  unfold Native.queryPoint
  rw [hx, hy]

/-- Exact alignment of all `2^20` stored circle domain points (`storedInitialCirclePoint20` =
`Native.domain`). -/
theorem storedInitialCirclePoint20_eq_domain (u : Fin 262144) (s : Fin 4) :
    (FieldInstanceVb.embed (AspisCircleGroupOrder.X (storedInitialCirclePoint20 (childIndex u s))),
     FieldInstanceVb.embed (storedInitialCirclePoint20 (childIndex u s)).1.2) =
      Native.domain (4 * u.val + s.val) := by
  have hdiv : (4 * u.val + s.val) / 4 = u.val := by have := s.isLt; omega
  have hmod : (4 * u.val + s.val) % 4 = s.val := by have := s.isLt; omega
  have hdom : Native.domain (4 * u.val + s.val) =
      fibrePoint24 (Native.queryPoint u.val).1 (Native.queryPoint u.val).2 s := by
    change fibrePoint24 (Native.queryPoint ((4 * u.val + s.val) / 4)).1
      (Native.queryPoint ((4 * u.val + s.val) / 4)).2
      ⟨(4 * u.val + s.val) % 4, Nat.mod_lt _ (by decide)⟩ = _
    rw [hdiv]
    congr 1
    exact Fin.ext hmod
  rw [hdom, ← storedInitialFibrePoint20_eq_queryPoint u,
      storedInitialCirclePoint20_x_slots, storedInitialCirclePoint20_y_slots]
  fin_cases s <;>
    simp [storedCircleSlotX20, storedCircleSlotY20, fibrePoint24, map_neg]

/-! ## 2. Chebyshev-Squaring Basis & Circle Polynomial Evaluation Identity -/

private theorem doubledFactor_step {K : Type} [Field K] (x : K) (b : Nat) :
    doubledFactor (2 * x * x - 1) b = doubledFactor x (b + 1) := by
  induction b with
  | zero =>
    simp [doubledFactor, sq, mul_assoc]
  | succ m ih =>
    change 2 * doubledFactor (2 * x * x - 1) m ^ 2 - 1 = 2 * doubledFactor x (m + 1) ^ 2 - 1
    rw [ih]

private theorem bitIndices_even_pos {k : Nat} (hk : k ≠ 0) (heven : k % 2 = 0) :
    k.bitIndices = (k / 2).bitIndices.map (· + 1) := by
  have hk2 : k = 2 * (k / 2) := by omega
  conv_lhs => rw [hk2]
  exact Nat.bitIndices_two_mul (k / 2)

private theorem bitIndices_odd {k : Nat} (hodd : k % 2 = 1) :
    k.bitIndices = 0 :: (k / 2).bitIndices.map (· + 1) := by
  have hk2 : k = 2 * (k / 2) + 1 := by omega
  conv_lhs => rw [hk2]
  simp [Nat.bitIndices_two_mul_add_one]

private theorem list_toFinset_map_succ (l : List Nat) :
    (l.map (· + 1)).toFinset = l.toFinset.image (· + 1) := by
  ext x; simp

/-- Exact equality between PVSim's `PTOP.ProtocolRecords.lineBasis` and G32's
`AspisCircleTensorBinding.naturalLineValue` over ANY field `K`. -/
theorem lineBasis_eq_naturalLineValue {K : Type} [Field K] (k : Nat) (x : K) :
    PTOP.ProtocolRecords.lineBasis k x = naturalLineValue x k := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      unfold PTOP.ProtocolRecords.lineBasis naturalLineValue
      simp
    · rw [PTOP.ProtocolRecords.lineBasis, if_neg hk0, ih (k / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide)) (2 * x * x - 1)]
      unfold naturalLineValue
      by_cases heven : k % 2 = 0
      · rw [if_pos heven, one_mul, bitIndices_even_pos hk0 heven, list_toFinset_map_succ]
        rw [Finset.prod_image (fun a _ b _ h => Nat.succ.inj h)]
        apply Finset.prod_congr rfl
        intro b _
        exact doubledFactor_step x b
      · have hodd : k % 2 = 1 := by omega
        rw [if_neg heven, bitIndices_odd hodd, List.toFinset_cons, list_toFinset_map_succ]
        have hnotmem : (0 : Nat) ∉ Finset.image (· + 1) (k / 2).bitIndices.toFinset := by
          simp
        rw [Finset.prod_insert hnotmem, Finset.prod_image (fun a _ b _ h => Nat.succ.inj h)]
        congr 1
        apply Finset.prod_congr rfl
        intro b _
        exact doubledFactor_step x b

private theorem sum_fin512_even_odd {K : Type} [Field K] (f : Fin 512 → K) :
    ∑ j : Fin 512, f j =
      (∑ d : Fin 256, f ⟨2 * d.val, by omega⟩) +
      (∑ d : Fin 256, f ⟨2 * d.val + 1, by omega⟩) := by
  let e : _root_.Equiv (Fin 256 ⊕ Fin 256) (Fin 512) :=
    { toFun := fun s => match s with
        | .inl d => ⟨2 * d.val, by omega⟩
        | .inr d => ⟨2 * d.val + 1, by omega⟩
      invFun := fun j =>
        if j.val % 2 = 0 then .inl ⟨j.val / 2, by omega⟩
        else .inr ⟨j.val / 2, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl d => simp
        | inr d => simp [show (2 * d.val + 1) % 2 ≠ 0 by omega, show (2 * d.val + 1) / 2 = d.val by omega]
      right_inv := fun j => by
        by_cases h : j.val % 2 = 0
        · simp only [h, ↓reduceIte]; apply Fin.ext; dsimp; omega
        · simp only [h, ↓reduceIte]; apply Fin.ext; dsimp; omega }
  rw [← Equiv.sum_comp e f, Fintype.sum_sum_type]
  rfl

private theorem lineBasis_two_mul {K : Type} [Field K] (d : Nat) (x : K) :
    PTOP.ProtocolRecords.lineBasis (2 * d) x = PTOP.ProtocolRecords.lineBasis d (2 * x * x - 1) := by
  by_cases hd0 : d = 0
  · subst hd0; simp [PTOP.ProtocolRecords.lineBasis]
  · rw [PTOP.ProtocolRecords.lineBasis, if_neg (by omega : 2 * d ≠ 0),
        if_pos (by omega : (2 * d) % 2 = 0), one_mul, show 2 * d / 2 = d by omega]

private theorem lineBasis_two_mul_add_one {K : Type} [Field K] (d : Nat) (x : K) :
    PTOP.ProtocolRecords.lineBasis (2 * d + 1) x = x * PTOP.ProtocolRecords.lineBasis d (2 * x * x - 1) := by
  rw [PTOP.ProtocolRecords.lineBasis, if_neg (by omega : 2 * d + 1 ≠ 0),
      if_neg (by omega : (2 * d + 1) % 2 ≠ 0), show (2 * d + 1) / 2 = d by omega]

-- expensive: Finset sums over the 512-term circle channels hit the recursion limit
set_option maxRecDepth 2048 in
private theorem circleEval_eq_initialP0_add_y_initialP1 {K : Type} [Field K] [NeZero (2 : K)]
    (m : InitialMessage K) (x y : K) :
    (initialP0 m).eval x + y * (initialP1 m).eval x =
      PTOP.ProtocolRecords.circleEval (n := 256) (fun i => m ⟨i.val, i.isLt⟩) x y := by
  unfold initialP0 initialP1
  rw [naturalCoefficientPolynomial_eval_eq_sum (by omega : 0 < 512),
      naturalCoefficientPolynomial_eval_eq_sum (by omega : 0 < 512)]
  have hsum0 : ∑ j : Fin 512, evenCoefficients (n := 512) m j * naturalLineValue x j.val =
      PTOP.ProtocolRecords.circleChannels (n := 256) (fun i => m ⟨i.val, i.isLt⟩) x 0 +
      x * PTOP.ProtocolRecords.circleChannels (n := 256) (fun i => m ⟨i.val, i.isLt⟩) x 2 := by
    rw [sum_fin512_even_odd]
    unfold PTOP.ProtocolRecords.circleChannels PTOP.ProtocolRecords.lineEval
    rw [Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro d _
      rw [← lineBasis_eq_naturalLineValue, lineBasis_two_mul]
      unfold evenCoefficients PTOP.ProtocolRecords.wire
      dsimp only
      have hidx : (⟨2 * (2 * d.val), by omega⟩ : Fin 1024) = ⟨4 * d.val + (0 : Fin 4).val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
    · apply Finset.sum_congr rfl
      intro d _
      rw [← lineBasis_eq_naturalLineValue, lineBasis_two_mul_add_one]
      unfold evenCoefficients PTOP.ProtocolRecords.wire
      dsimp only
      have hidx : (⟨2 * (2 * d.val + 1), by omega⟩ : Fin 1024) = ⟨4 * d.val + (2 : Fin 4).val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; ring
  have hsum1 : ∑ j : Fin 512, oddCoefficients (n := 512) m j * naturalLineValue x j.val =
      PTOP.ProtocolRecords.circleChannels (n := 256) (fun i => m ⟨i.val, i.isLt⟩) x 1 +
      x * PTOP.ProtocolRecords.circleChannels (n := 256) (fun i => m ⟨i.val, i.isLt⟩) x 3 := by
    rw [sum_fin512_even_odd]
    unfold PTOP.ProtocolRecords.circleChannels PTOP.ProtocolRecords.lineEval
    rw [Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro d _
      rw [← lineBasis_eq_naturalLineValue, lineBasis_two_mul]
      unfold oddCoefficients PTOP.ProtocolRecords.wire
      dsimp only
      have hidx : (⟨2 * (2 * d.val) + 1, by omega⟩ : Fin 1024) = ⟨4 * d.val + (1 : Fin 4).val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
    · apply Finset.sum_congr rfl
      intro d _
      rw [← lineBasis_eq_naturalLineValue, lineBasis_two_mul_add_one]
      unfold oddCoefficients PTOP.ProtocolRecords.wire
      dsimp only
      have hidx : (⟨2 * (2 * d.val + 1) + 1, by omega⟩ : Fin 1024) = ⟨4 * d.val + (3 : Fin 4).val, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; ring
  rw [hsum0, hsum1]
  unfold PTOP.ProtocolRecords.circleEval
  ring

private theorem algebraMap_zmod_qm31Exact_eq_embed (a : ZMod AspisCircleGroupOrder.P) :
    qm31Equiv.symm (algebraMap (ZMod AspisCircleGroupOrder.P) QM31Exact a) =
      FieldInstanceVb.embed a := by
  have h : (qm31Equiv.symm.toRingHom.comp (algebraMap (ZMod AspisCircleGroupOrder.P) QM31Exact)) =
      FieldInstanceVb.embed := Subsingleton.elim _ _
  exact RingHom.congr_fun h a

private theorem circleEval_map {K L : Type} [Field K] [Field L] (f : K →+* L)
    (q : Fin (4 * 256) → K) (x y : K) :
    f (PTOP.ProtocolRecords.circleEval q x y) =
      PTOP.ProtocolRecords.circleEval (fun i => f (q i)) (f x) (f y) := by
  have hlb : ∀ (k : Nat) (z : K), f (PTOP.ProtocolRecords.lineBasis k z) = PTOP.ProtocolRecords.lineBasis k (f z) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro z
      by_cases hk0 : k = 0
      · subst hk0; simp [PTOP.ProtocolRecords.lineBasis]
      · conv_lhs => rw [PTOP.ProtocolRecords.lineBasis, if_neg hk0]
        conv_rhs => rw [PTOP.ProtocolRecords.lineBasis, if_neg hk0]
        rw [map_mul, ih (k / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide))]
        by_cases he : k % 2 = 0 <;> simp [he, map_sub, map_mul, map_one, map_ofNat]
  unfold PTOP.ProtocolRecords.circleEval PTOP.ProtocolRecords.circleChannels PTOP.ProtocolRecords.lineEval
  simp only [map_add, map_mul, map_sub, map_one, map_ofNat, map_sum, hlb]

attribute [local irreducible] Native.domain storedInitialCirclePoint20

/-- **Circle Encoder Identity (`QM31Exact`)**: G32's `exactInitialEncoder` on `QM31Exact` matches
PVSim's `circleEval` on `Native.domain (4 * u + s)`. -/
theorem circleEval_eq_exactInitialEncoder_qm31 (m : InitialMessage QM31Exact)
    (u : Fin 262144) (s : Fin 4) :
    qm31Equiv.symm (exactInitialEncoder m (childIndex u s)) =
      PTOP.ProtocolRecords.circleEval (n := 256) (fun i => qm31Equiv.symm (m ⟨i.val, i.isLt⟩))
        (Native.domain (4 * u.val + s.val)).1 (Native.domain (4 * u.val + s.val)).2 := by
  unfold exactInitialEncoder
  dsimp only
  rw [circleEval_eq_initialP0_add_y_initialP1]
  have hmap := circleEval_map qm31Equiv.symm.toRingHom (fun i : Fin (4 * 256) => m ⟨i.val, i.isLt⟩)
    (algebraMap (ZMod AspisCircleGroupOrder.P) QM31Exact (AspisCircleGroupOrder.X (storedInitialCirclePoint20 (childIndex u s))))
    (algebraMap (ZMod AspisCircleGroupOrder.P) QM31Exact (storedInitialCirclePoint20 (childIndex u s)).1.2)
  change qm31Equiv.symm.toRingHom _ = _
  rw [hmap]
  have hpt := storedInitialCirclePoint20_eq_domain u s
  have hpt1 := congrArg Prod.fst hpt
  have hpt2 := congrArg Prod.snd hpt
  dsimp only at hpt1 hpt2
  have hx : qm31Equiv.symm.toRingHom (algebraMap (ZMod AspisCircleGroupOrder.P) QM31Exact
      (AspisCircleGroupOrder.X (storedInitialCirclePoint20 (childIndex u s)))) =
      (Native.domain (4 * u.val + s.val)).1 :=
    (algebraMap_zmod_qm31Exact_eq_embed _).trans hpt1
  have hy : qm31Equiv.symm.toRingHom (algebraMap (ZMod AspisCircleGroupOrder.P) QM31Exact
      (storedInitialCirclePoint20 (childIndex u s)).1.2) =
      (Native.domain (4 * u.val + s.val)).2 :=
    (algebraMap_zmod_qm31Exact_eq_embed _).trans hpt2
  rw [hx, hy]
  rfl

/-- **Circle Encoder Identity (`M31Exact`)**: G32's `exactInitialEncoder` on `M31Exact` matches
PVSim's `circleEval` on `Native.domain (4 * u + s)`. -/
theorem circleEval_eq_exactInitialEncoder_m31 (m : InitialMessage M31Exact)
    (u : Fin 262144) (s : Fin 4) :
    FieldInstanceVb.embed (exactInitialEncoder m (childIndex u s)) =
      PTOP.ProtocolRecords.circleEval (n := 256) (fun i => FieldInstanceVb.embed (m ⟨i.val, i.isLt⟩))
        (Native.domain (4 * u.val + s.val)).1 (Native.domain (4 * u.val + s.val)).2 := by
  have henc := congrFun (AspisRefine.HonestEncoderMap.encoder AspisRefine.WideW1X.embedQ m) (childIndex u s)
  rw [← qm31Equiv_symm_embedQ, ← henc, circleEval_eq_exactInitialEncoder_qm31]
  congr 1

/-! ## 3. `s2Row` Permutation & Byte-Serialization Codecs -/

theorem s2Row_eq_rowS2 (j : Fin 1024) :
    PTOP.ProtocolRecords.s2Row j = AspisRefine.LibraW6.rowS2 j := by
  apply Fin.ext
  have h1 : (PTOP.ProtocolRecords.s2Row j).val = PTOP.TraceLinkP.s2Row j.val :=
    PTOP.TracePhysP.s2_transcription j
  rw [h1]
  unfold PTOP.TraceLinkP.s2Row AspisRefine.LibraW6.rowS2 AspisRefine.LibraW6.rowS2Nat
  dsimp only
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private theorem encodeWordLE_apply (w : AspisR1.RetainedFieldByteCodec.RawWord) (k : Fin 4) :
    AspisR1.RetainedFieldByteCodec.encodeWordLE w k =
      ⟨(w.val / 256 ^ k.val) % 256, Nat.mod_lt _ (by decide)⟩ := by
  let b : AspisR1.RetainedFieldByteCodec.WordBytes :=
    fun i => ⟨(w.val / 256 ^ i.val) % 256, Nat.mod_lt _ (by decide)⟩
  have hdec : AspisR1.RetainedFieldByteCodec.decodeWordLE b = w := by
    apply Fin.ext
    change (w.val / 1) % 256 + 256 * ((w.val / 256) % 256) +
        65536 * ((w.val / 65536) % 256) + 16777216 * ((w.val / 16777216) % 256) = w.val
    have hlt : w.val < 4294967296 := w.isLt
    omega
  have henc := AspisR1.RetainedFieldByteCodec.encodeWordLE_decodeWordLE b
  rw [hdec] at henc
  exact congrFun henc k

private theorem le4_eq_ofFn_encodeM31LE (v : AspisR1.RetainedFieldByteCodec.M31Value) :
    PVSim.Prelude.le v.val 4 = List.ofFn (AspisR1.RetainedFieldByteCodec.encodeM31LE v) := by
  apply List.ext_getElem
  · simp [PVSim.Prelude.le]
  · intro i h1 h2
    have hi : i < 4 := by simpa using h2
    simp only [PVSim.Prelude.le, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact (encodeWordLE_apply (AspisR1.RetainedFieldByteCodec.m31AsRawWord v) ⟨i, hi⟩).symm

theorem le4_eq_encodeM31 (a : M31Exact) :
    PVSim.Prelude.le ((MRep.symm (FieldInstanceVb.embed a)) 0).val 4 =
      ExactLeafFieldCodec.encodeM31 a := by
  have hval : ((MRep.symm (FieldInstanceVb.embed a)) 0).val = a.val := by
    rw [mrep_symm_val_eq_limb]
    rfl
  rw [hval]
  exact le4_eq_ofFn_encodeM31LE (AspisR1.RetainedExactLimbCodec.m31ResidueEquiv.symm a)

theorem rawQ23_eq_encodeQM31 (q : QM31Exact) :
    rawQ23 (MRep.symm (qm31Equiv.symm q)) = ExactLeafFieldCodec.encodeQM31 q := by
  let limbs := AspisR1.RetainedExactLimbCodec.qm31ExactLimbEquiv.symm q
  have hlimbs : ∀ k : Fin 4, ((MRep.symm (qm31Equiv.symm q)) k).val = (limbs k).val := by
    intro k
    rw [mrep_symm_val_eq_limb]
    fin_cases k <;> rfl
  have hcat : rawQ23 (MRep.symm (qm31Equiv.symm q)) =
      (List.finRange 4).flatMap (fun k => List.ofFn (AspisR1.RetainedFieldByteCodec.encodeM31LE (limbs k))) := by
    unfold rawQ23
    apply List.flatMap_congr
    intro k _
    rw [hlimbs k]
    exact le4_eq_ofFn_encodeM31LE (limbs k)
  rw [hcat]
  unfold ExactLeafFieldCodec.encodeQM31 AspisR1.ListFieldCodec.encodeQM31Bytes
  apply List.ext_getElem
  · simp [List.length_flatMap]
  · intro idx h1 h2
    have hlt : idx < 16 := by simpa using h2
    have hrhs : (List.ofFn (AspisR1.RetainedFieldByteCodec.encodeQM31LE limbs))[idx]'h2 =
        AspisR1.RetainedFieldByteCodec.encodeM31LE (limbs ⟨idx / 4, by change idx / 4 < 4; omega⟩)
          ⟨idx % 4, by omega⟩ := by
      rw [List.getElem_ofFn]
      have hidx_eq : (⟨idx, hlt⟩ : Fin 16) =
          AspisR1.RetainedFieldByteCodec.limbByteIndex ⟨idx / 4, by omega⟩ ⟨idx % 4, by omega⟩ := by
        apply Fin.ext
        rw [AspisR1.RetainedFieldByteCodec.limbByteIndex_val]
        dsimp only
        omega
      rw [hidx_eq]
      exact congrFun (AspisR1.RetainedFieldByteCodec.qm31LimbBytes_encodeQM31LE limbs ⟨idx / 4, by omega⟩)
        ⟨idx % 4, by omega⟩
    rw [hrhs]
    have hflat : ((List.finRange 4).flatMap (fun k => List.ofFn (AspisR1.RetainedFieldByteCodec.encodeM31LE (limbs k)))) =
        List.ofFn (AspisR1.RetainedFieldByteCodec.encodeM31LE (limbs 0)) ++
        List.ofFn (AspisR1.RetainedFieldByteCodec.encodeM31LE (limbs 1)) ++
        List.ofFn (AspisR1.RetainedFieldByteCodec.encodeM31LE (limbs 2)) ++
        List.ofFn (AspisR1.RetainedFieldByteCodec.encodeM31LE (limbs 3)) := by
      simp [List.finRange_succ, List.append_assoc]
    have hget : ∀ (l0 l1 l2 l3 : List (Fin 256))
        (hl0 : l0.length = 4) (hl1 : l1.length = 4) (hl2 : l2.length = 4) (hl3 : l3.length = 4)
        (i : Nat) (hi : i < (l0 ++ l1 ++ l2 ++ l3).length),
        (l0 ++ l1 ++ l2 ++ l3)[i]'hi =
          if h0 : i < 4 then l0[i]'(by omega)
          else if h1 : i < 8 then l1[i - 4]'(by omega)
          else if h2 : i < 12 then l2[i - 8]'(by omega)
          else l3[i - 12]'(by simp [hl0, hl1, hl2, hl3] at hi; omega) := by
      intro l0 l1 l2 l3 hl0 hl1 hl2 hl3 i hi
      by_cases h0 : i < 4
      · simp only [h0, ↓reduceDIte]
        rw [List.getElem_append_left (by simp [hl0, hl1, hl2]; omega),
            List.getElem_append_left (by simp [hl0, hl1]; omega),
            List.getElem_append_left (by omega)]
      · by_cases h1 : i < 8
        · simp only [h0, h1, ↓reduceDIte]
          rw [List.getElem_append_left (by simp [hl0, hl1, hl2]; omega),
              List.getElem_append_left (by simp [hl0, hl1]; omega),
              List.getElem_append_right (by omega)]
          simp [hl0]
        · by_cases h2 : i < 12
          · simp only [h0, h1, h2, ↓reduceDIte]
            rw [List.getElem_append_left (by simp [hl0, hl1, hl2]; omega),
                List.getElem_append_right (by simp [hl0, hl1]; omega)]
            simp [hl0, hl1]
          · simp only [h0, h1, h2, ↓reduceDIte]
            rw [List.getElem_append_right (by simp [hl0, hl1, hl2]; omega)]
            simp [hl0, hl1, hl2]
    have hlhs := hget _ _ _ _ (List.length_ofFn) (List.length_ofFn) (List.length_ofFn) (List.length_ofFn)
      idx (by rwa [← hflat])
    rw [show ((List.finRange 4).flatMap (fun k => List.ofFn (AspisR1.RetainedFieldByteCodec.encodeM31LE (limbs k))))[idx]'h1 =
        (List.ofFn (AspisR1.RetainedFieldByteCodec.encodeM31LE (limbs 0)) ++
         List.ofFn (AspisR1.RetainedFieldByteCodec.encodeM31LE (limbs 1)) ++
         List.ofFn (AspisR1.RetainedFieldByteCodec.encodeM31LE (limbs 2)) ++
         List.ofFn (AspisR1.RetainedFieldByteCodec.encodeM31LE (limbs 3)))[idx]'(by rwa [← hflat]) by
      congr 1]
    rw [hlhs]
    by_cases h0 : idx < 4
    · rw [dif_pos h0, List.getElem_ofFn]
      have hd : idx / 4 = 0 := by omega
      have hm : idx % 4 = idx := by omega
      congr 1 <;> [exact congrArg limbs (Fin.ext hd.symm); exact Fin.ext hm.symm]
    · by_cases h1' : idx < 8
      · rw [dif_neg h0, dif_pos h1', List.getElem_ofFn]
        have hd : idx / 4 = 1 := by omega
        have hm : idx % 4 = idx - 4 := by omega
        congr 1 <;> [exact congrArg limbs (Fin.ext hd.symm); exact Fin.ext hm.symm]
      · by_cases h2' : idx < 12
        · rw [dif_neg h0, dif_neg h1', dif_pos h2', List.getElem_ofFn]
          have hd : idx / 4 = 2 := by omega
          have hm : idx % 4 = idx - 8 := by omega
          congr 1 <;> [exact congrArg limbs (Fin.ext hd.symm); exact Fin.ext hm.symm]
        · rw [dif_neg h0, dif_neg h1', dif_neg h2', List.getElem_ofFn]
          have hd : idx / 4 = 3 := by omega
          have hm : idx % 4 = idx - 12 := by omega
          congr 1 <;> [exact congrArg limbs (Fin.ext hd.symm); exact Fin.ext hm.symm]

/-! ## 4. Stage 6 Headline Theorem: Exact 480-Byte C1 Leaf Equality -/

/-- **Stage 6 — Exact 480-Byte C1 Leaf Equality**:
PVSim's `c1Leaf23 ... Native.domain` equals G32's
`MixedLeafEncoding.encodeC1 (HonestWordPacking.c1 (rustC1Word (mBaseOf C) (m28Of dCol)) u)`
for every leaf index `u < 2^18`. -/
theorem c1Leaf23_eq_encodeC1
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (H : Bytes → State) (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (coins : Bytes) (k8 : Fin 8) (readyRaw : PVSim.Prelude.Ready)
    (hp_eq : pvPairOfRun H (runOf k8).1 (runOf k8).2 =
      readyPair23 modelPivot pvG MBase pvLayout MWords MTower (restrictReady21 readyRaw))
    (u : Fin 262144) :
    let T := NonVacuityW12.honestTrace x w hwh.1
    let rand := (slicerOfPVSim H runOf).slice coins k8
    let C := rustMaskedTrace T rand.m
    let dCol := balancedD rand.dRaw
    let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
    (c1Leaf23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
      (WR c).pre (WR c).index (WR c).variant Native.domain
      (restrictReady21 readyRaw) u.val).val =
    MixedLeafEncoding.encodeC1 (AspisRefine.HonestWordPacking.c1 c1w u.val) := by
  dsimp only
  set T := NonVacuityW12.honestTrace x w hwh.1
  set rand := (slicerOfPVSim H runOf).slice coins k8
  set C := rustMaskedTrace T rand.m
  set dCol := balancedD rand.dRaw
  set c1w := rustC1Word (mBaseOf C) (m28Of dCol)
  unfold c1Leaf23 MixedLeafEncoding.encodeC1
  rw [List.ofFn_eq_map, List.flatMap_map]
  apply List.flatMap_congr
  intro s _
  unfold MixedLeafEncoding.encodeC1Slot
  rw [List.ofFn_eq_map, List.flatMap_map]
  have hidx : AspisRefine.HonestWordPacking.initialIndex u.val s = childIndex u s :=
    AspisRefine.HonestWordPacking.initialIndex_child u s
  refine congrArg₂ List.append ?_ ?_
  · apply List.flatMap_congr
    intro l _
    change PVSim.Prelude.le
      ((MRep.symm (circleL (Native.domain (4 * u.val + s.val)).1 (Native.domain (4 * u.val + s.val)).2
        (coefficient (PR c).g.order (columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c))
          MWords MTower (WR c).pre (WR c).index (WR c).variant
          (restrictReady21 readyRaw) 0 0 ⟨l.val, by omega⟩)))) 0).val 4 =
      ExactLeafFieldCodec.encodeM31 (exactInitialEncoder (mBaseOf C l) (AspisRefine.HonestWordPacking.initialIndex u.val s))
    rw [hidx, ← le4_eq_encodeM31]
    refine congrArg (fun z => PVSim.Prelude.le ((MRep.symm z) 0).val 4) ?_
    rw [circleEval_eq_exactInitialEncoder_m31]
    unfold circleL
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coefficient, LinearEquiv.coe_mk, Equiv.coe_fn_mk]
    refine congrArg (fun q => PTOP.ProtocolRecords.circleEval (n := 256) q
      (Native.domain (4 * u.val + s.val)).1 (Native.domain (4 * u.val + s.val)).2) ?_
    funext i
    have hord : (PR c).g.order i = PTOP.TracePhysP.physEquiv (PTOP.ProtocolRecords.s2Row ⟨i.val, i.isLt⟩) := rfl
    rw [hord, s2Row_eq_rowS2 ⟨i.val, i.isLt⟩]
    unfold mBaseOf
    by_cases hl16 : l.val < 16
    · exact (rustMaskedTrace_eq_columnsAt23_base c x w hwh htrace H runOf coins k8 readyRaw hp_eq 0 0
        ⟨l.val, hl16⟩ (AspisRefine.LibraW6.rowS2 ⟨i.val, i.isLt⟩)).symm
    · have hcc : l.val - 16 < 10 := by omega
      have hfl : (⟨l.val, by omega⟩ : Fin 29) = ⟨16 + (l.val - 16), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfl]
      exact (rustMaskedTrace_eq_columnsAt23_maskOnly c x w hwh H runOf coins k8 readyRaw hp_eq 0 0
        ⟨l.val - 16, hcc⟩ (AspisRefine.LibraW6.rowS2 ⟨i.val, i.isLt⟩)).symm
  · change rawQ23 (MRep.symm (circleL (Native.domain (4 * u.val + s.val)).1 (Native.domain (4 * u.val + s.val)).2
      (coefficient (PR c).g.order (columnsAt23 modelPivot (PR c).g MBase (protocolLayout (PR c))
        MWords MTower (WR c).pre (WR c).index (WR c).variant
        (restrictReady21 readyRaw) 0 0 28)))) =
      ExactLeafFieldCodec.encodeQM31 (exactInitialEncoder (m28Of dCol) (AspisRefine.HonestWordPacking.initialIndex u.val s))
    rw [hidx, ← rawQ23_eq_encodeQM31]
    refine congrArg (fun z => rawQ23 (MRep.symm z)) ?_
    rw [circleEval_eq_exactInitialEncoder_qm31]
    unfold circleL
    simp only [LinearMap.coe_mk, AddHom.coe_mk, coefficient, LinearEquiv.coe_mk, Equiv.coe_fn_mk]
    refine congrArg (fun q => PTOP.ProtocolRecords.circleEval (n := 256) q
      (Native.domain (4 * u.val + s.val)).1 (Native.domain (4 * u.val + s.val)).2) ?_
    funext i
    have hord : (PR c).g.order i = PTOP.TracePhysP.physEquiv (PTOP.ProtocolRecords.s2Row ⟨i.val, i.isLt⟩) := rfl
    rw [hord, s2Row_eq_rowS2 ⟨i.val, i.isLt⟩]
    unfold m28Of
    exact (balancedD_eq_columnsAt23 c H runOf coins k8 readyRaw hp_eq 0 0
      (AspisRefine.LibraW6.rowS2 ⟨i.val, i.isLt⟩)).symm

/-- **Stage 7 — Unconditional C1 Merkle Root Equality (`r0_PV = r0_G32`)**:
Chains Stage 6 (`c1Leaf23_eq_encodeC1`) + Stage 4 (`slicerOfPVSim_of_material_accepted`) into
`CpAlignMerkleTrees.root0_pvsim_eq_g32`. -/
theorem root0_eq_of_slicerOfPVSim
    (c : CompiledPayment) (x : R0P.Public HonestSpend.M31) (w : SpendRelation.Wspend)
    (hwh : WalletHonest20 x w)
    (htrace : ∀ (col : Fin 16) (row : Fin 1024),
      absM31PA ((c.compiled.semantic_c1.c1.val[col.val]!).val[row.val]!) =
        NonVacuityW12.honestTrace x w hwh.1 (col.castAdd 13) row)
    (pub : AspisRR.Public) (H : Bytes → State)
    (runOf : Fin 8 → PVSim.Prelude.Context × PVSim.Prelude.Secrets)
    (store : PVSim.Prelude.Store) (coins : Bytes) (k8 : Fin 8)
    (readyRaw : PVSim.Prelude.Ready)
    (hmat : (PVSim.Prelude.material H
      (PVSim.Causal.eraseEncoder ((rowOf c realModelGuard4).data k8.val).encoder)
      ((rowOf c realModelGuard4).data k8.val).witness
      (runOf k8).1 (runOf k8).2 store).outcome = .Accepted readyRaw) :
    let T := NonVacuityW12.honestTrace x w hwh.1
    let rand := (slicerOfPVSim H runOf).slice coins k8
    let C := rustMaskedTrace T rand.m
    let dCol := balancedD rand.dRaw
    let c1w := rustC1Word (mBaseOf C) (m28Of dCol)
    PVSim.PModel.foldRow pub H ⟨k8.val, readyRaw.payload, readyRaw.c1Salt⟩ 18 0 =
      AspisRefine.NodeMerkleW14.root0OfN AspisRR.RoundKS23.node H
        (AspisRefine.HonestWordPacking.c1 c1w) rand.salts := by
  dsimp only
  have hsc := slicerOfPVSim_of_material_accepted H
    (PVSim.Causal.eraseEncoder ((rowOf c realModelGuard4).data k8.val).encoder)
    ((rowOf c realModelGuard4).data k8.val).witness
    runOf store coins k8 readyRaw hmat
  have hpay : ∀ i, i < 2 ^ 18 →
      readyRaw.payload i =
        MixedLeafEncoding.encodeC1 (AspisRefine.HonestWordPacking.c1
          (rustC1Word (mBaseOf (rustMaskedTrace (NonVacuityW12.honestTrace x w hwh.1)
            ((slicerOfPVSim H runOf).slice coins k8).m))
            (m28Of (balancedD ((slicerOfPVSim H runOf).slice coins k8).dRaw))) i) := by
    intro i hi
    have hraw_pay : readyRaw.payload i =
        (c1Leaf23 modelPivot (PR c).g MBase (protocolLayout (PR c)) MWords MTower MRep
          (WR c).pre (WR c).index (WR c).variant Native.domain
          (restrictReady21 readyRaw) i).val := by
      unfold PVSim.Prelude.material at hmat
      cases hm : (PVSim.Prelude.stream H false (PVSim.Prelude.answer H
        (PVSim.Prelude.maskFrame (runOf k8).1 (runOf k8).2.root)) 21345 PVSim.Prelude.initial).value with
      | none => simp [hm] at hmat
      | some ms =>
        simp only [hm] at hmat
        cases hd : (PVSim.Prelude.stream H true (PVSim.Prelude.answer H (.dSeed
          (PVSim.Prelude.answer H (PVSim.Prelude.bindingFrame (runOf k8).1))
          (PVSim.Prelude.answer H (PVSim.Prelude.sourceFrame (runOf k8).1 (runOf k8).2.root))))
          4096 PVSim.Prelude.initial).value with
        | none => simp [hd] at hmat
        | some ds =>
          simp only [hd, PVSim.Prelude.Outcome.Accepted.injEq] at hmat
          subst hmat
          rw [rowOf_encoder_eq c realModelGuard4 k8.val]
          rfl
    rw [hraw_pay]
    exact c1Leaf23_eq_encodeC1 c x w hwh htrace H runOf coins k8 readyRaw hsc.2.2.2.2.2.2 ⟨i, hi⟩
  have hsalt : ∀ i, i < 2 ^ 18 →
      readyRaw.c1Salt i = ((slicerOfPVSim H runOf).slice coins k8).salts 0 i := by
    intro i _
    exact (congrFun hsc.2.2.2.1 i).symm
  exact root0_pvsim_eq_g32 pub H ⟨k8.val, readyRaw.payload, readyRaw.c1Salt⟩ _ _ hpay hsalt

end CpAlign
end
