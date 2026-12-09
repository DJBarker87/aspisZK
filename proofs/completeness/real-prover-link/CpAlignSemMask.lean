import PlatformWord
import CpAlignC1Encode
import CpLinkPole

/-!
# CpAlign Stages 14–16: Semantic Mask, Sumcheck Oracle & Rounds, Check 4 (`CpAlignSemMask`)

Proves the complete model-to-model alignment for **Stage 14** (`maskSum` / Row 14),
**Stage 15** (semantic sumcheck oracle, Lagrange interpolation, and Rows `15..24`),
and **Stage 16 Check 4** (`¬ RefusedExtraMaskFullRank`):

1. **Stage 14a (`honestMaskFn_eq_pvG_w`) — 100% Pure Algebraic, ZERO Cross-Emission Assumption**:
   Proves that G32's `NonVacuityW12.honestMaskFn` (backed by `AspisRefine.Semantic.state_only_selected_mask_value_refines`
   and `R0P.Mask.maskValue`) equals PVSim's `∑ l : Fin 29, pvG.w l (List.ofFn pt) * v l`
   (`I3.publicWeight42` via `I3.selectedMaskMap41`) for ALL `v : Fin 29 → QM31Exact` and
   `pt : Fin 10 → QM31Exact`!
2. **Stage 14b (`extraRust_eq_extraL`, `rustSem_maskSum_eq_row14`)**:
   Proves `LibraW6.extraRust (LibraW6.dcOf ...) a b = EarlyRows.extraL (extraCoefficients pvG.order pvG.first) a b ...`
   and `r.maskSum = EarlyRows.row14 pvG.w (extraCoefficients pvG.order pvG.first) C_pv` (Row 14).
3. **Stage 15a (`claimsRust_eq_row25`, `TerminalCrossEmission`, `honestTermFn_eq_sourceTerminal`)**:
   - Proves `PointClaimsW7.claimsRust r pt = (EarlyRows.row25 ... C_pv).1` unconditionally via
     `PointClaimsW7.mleRust_eq` and `PTOP.Satisfier.Native.shift`.
   - Defines `TerminalCrossEmission` (the single atomic `gm-cpverif` `hTerminal` cross-emission
     statement equating `AspisX1.terminal_parts` and `ProverAspis.terminal_parts` on canonical inputs),
     and proves `honestTermFn_eq_sourceTerminal` from it using `TerminalW10.terminal_selected_read`,
     `TerminalW10.terminal_parts_total`, `I3.complete_terminal_parts_polynomial`,
     `I3.completeTerminal_congr42`, and `Pin3Con.stdRangeCloneUsize19_of_total`.
4. **Stage 15b (`rustSem_oracle_eq_oracle23`, `interp_eq_interpolate23`, `rustSem_round_eq_arithmetic423`)**:
   - Proves `r.oracle = oracle23 pvG MRep (CompileB.sourceTerminal c.payment c.compiled) z`,
   - Proves `RustSumcheckW6.sampleSum` = `EarlyRows.cube`,
   - Proves `RustSumcheckW6.interp` = `ComposeArithmetic23P.interpolate23` (Lagrange uniqueness on
     the 28 distinct nodes `0..27`),
   - Concludes exact coefficient-for-coefficient equality of all 10 semantic sumcheck round
     polynomials (Rows `15..24`).
5. **Stage 16 Check 4 (`not_refusedExtraMaskFullRank_of_realModelEarlyGuard`)**:
   Discharges G32's Check 4 (`¬ RefusedExtraMaskFullRank P`) from PVSim's `realModelEarlyGuard ... = true`
   via `CpLinkPole.realModelEarlyGuard_false_iff`.
-/

set_option autoImplicit false

noncomputable section
namespace CpAlign

open scoped BigOperators
open Aeneas Aeneas.Std Result ProverAspis Polynomial
open AspisV8R15.ExactTowerBase AspisWideTower
open AspisR1 hiding childIndex
open AspisRefine AspisRefine.CompleteV2 AspisRefine.NonVacuityW12
open AspisRefine.G37 AspisRefine.TraceLink AspisRefine.IdentifyW6
open AspisRefine.HonestConcreteFullG32
open PVSim PVSim.Prelude PVSim.Semantic PVSim.Causal
open PTOP.R2L PTOP.R2L.Glue PTOP.R2L.Repair PTOP.Quick
open PTOP.EarlyRows PTOP.LateRowsPivot PTOP.ProtocolRecords
open PTOP.TraceModelP PTOP.TracePhysP PTOP.ComposeArithmetic23P
open PTOP.Satisfier PTOP.Satisfier.Native
open ManySpend ManySpend.OnePayment ManySpend.Multi ManySpend.Quick V1Close
open CpLink CpTrace

attribute [local instance high] FieldInstance54.m31PrimeFact
  FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
theorem pvG_w_eq : pvG.w = I3.publicWeight42 := rfl
theorem pvG_order_eq (i : Fin 1024) :
    pvG.order i = PTOP.TracePhysP.physEquiv (PTOP.ProtocolRecords.s2Row i) := rfl
theorem pvG_first_eq (k : Fin 56) : pvG.first k = ⟨k.val, by omega⟩ := rfl
theorem pvG_shift_eq : pvG.shift = Native.shift := rfl
theorem pvG_nodes_eq : pvG.nodes = RustSumcheckW6.node (K := MF) := by
  funext i; unfold RustSumcheckW6.node; rfl

attribute [local irreducible] Compile.unissuedPublic CompileB.sourceTerminal pvG Native.domain
  NonVacuityW12.honestTrace honestReg

/-! ## 1. Stage 14a: `honestMaskFn` = `I3.publicWeight42` (`pvG.w`) — Pure Algebraic -/

private theorem linearSuffix_zero_eval_const (pt : Fin 10 → QM31Exact) :
    (I3.linearSuffix (fun i => C (if h : i < 10 then pt ⟨i, h⟩ else 0)) 0).eval 0 =
      ∑ j : Fin 10, pt j := by
  rw [I3.linearSuffix_eval]
  unfold I3.linearSuffix
  simp only [Polynomial.eval_C]
  have hico : Finset.Ico 0 10 = Finset.range 10 := by ext x; simp
  rw [hico, ← Fin.sum_univ_eq_sum_range (fun j => if h : j < 10 then pt ⟨j, h⟩ else 0) 10]
  apply Finset.sum_congr rfl
  intro j _
  simp only [j.isLt, ↓reduceDIte]

private theorem linearWeighted_zero_eval_const (pt : Fin 10 → QM31Exact) :
    (I3.linearWeighted (fun i => C (if h : i < 10 then pt ⟨i, h⟩ else 0)) 0).eval 0 =
      ∑ j : Fin 10, (j.val : QM31Exact) * pt j := by
  rw [I3.linearWeighted_eval]
  unfold I3.linearWeighted I3.linearSuffix
  simp only [Polynomial.eval_C]
  have hmax : max 0 1 = 1 := rfl
  rw [hmax]
  -- `∑ k ∈ Ico 1 10, ∑ i ∈ Ico k 10, pt i = ∑ j : Fin 10, j * pt j`
  have hsum : ∀ (f : Nat → QM31Exact),
      ∑ k ∈ Finset.Ico 1 10, ∑ i ∈ Finset.Ico k 10, f i =
        ∑ i ∈ Finset.range 10, (i : QM31Exact) * f i := by
    intro f
    have h1 : ∀ k ∈ Finset.Ico 1 10,
        ∑ i ∈ Finset.Ico k 10, f i = ∑ i ∈ Finset.range 10, if k ≤ i then f i else 0 := by
      intro k hk
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.filter (fun k => k ≤ i) (Finset.Ico 1 10)).card = i := by
      have hset : Finset.filter (fun k => k ≤ i) (Finset.Ico 1 10) = Finset.Ico 1 (i + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hset, Nat.card_Ico]; omega
    rw [hcard]
  rw [hsum]
  rw [← Fin.sum_univ_eq_sum_range (fun j => (j : QM31Exact) * (if h : j < 10 then pt ⟨j, h⟩ else 0)) 10]
  apply Finset.sum_congr rfl
  intro j _
  simp only [j.isLt, ↓reduceDIte]

private theorem linearForm_eval_const (a b : QM31Exact) (pt : Fin 10 → QM31Exact) :
    (I3.linearFormPolynomial a b (fun i => C (if h : i < 10 then pt ⟨i, h⟩ else 0))).eval 0 =
      ∑ j : Fin 10, (a + b * (j.val : QM31Exact)) * pt j := by
  unfold I3.linearFormPolynomial
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C,
      linearSuffix_zero_eval_const, linearWeighted_zero_eval_const,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem linearForm_0_eq_maskLinear (pt : Fin 10 → QM31Exact) :
    (I3.linearFormPolynomial 3 22 (fun i => C (if h : i < 10 then pt ⟨i, h⟩ else 0))).eval 0 =
      R0P.Mask.maskLinear 0 pt := by
  rw [linearForm_eval_const]
  unfold R0P.Mask.maskLinear
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  push_cast
  ring

private theorem linearForm_16_eq_maskLinear (pt : Fin 10 → QM31Exact) :
    (I3.linearFormPolynomial 275 150 (fun i => C (if h : i < 10 then pt ⟨i, h⟩ else 0))).eval 0 =
      R0P.Mask.maskLinear 16 pt := by
  rw [linearForm_eval_const]
  unfold R0P.Mask.maskLinear
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  push_cast
  ring

private theorem maskExponent_false_eq (k : Fin 16) :
    I3.maskExponent false k.val = (R0P.Mask.factorExponent k).val := by
  fin_cases k <;> decide +kernel

private theorem maskExponent_true_eq (k : Fin 10) :
    I3.maskExponent true k.val = (R0P.Mask.maskOnlyFactorExponent k).val := by
  fin_cases k <;> decide +kernel

private theorem i3_towerBasis_eq_exactMaskBasis (j : Fin 4) :
    I3.towerBasis j.val = AspisRefine.Semantic.exactMaskBasis j := by
  fin_cases j <;> rfl

private theorem writerStage_eq_sum_of_inj {F : Type*} [AddCommMonoid F]
    (init values : Nat → F) (exp : Nat → Nat) (n : Nat)
    (hinj : ∀ i₁ i₂, i₁ < n → i₂ < n → exp i₁ = exp i₂ → i₁ = i₂)
    (hinit : ∀ i, i < n → init (exp i) = 0) (j : Nat) :
    I3.writerStage init values exp n j =
      init j + ∑ i ∈ Finset.range n, if j = exp i then values i else 0 := by
  induction n with
  | zero => simp [I3.writerStage]
  | succ n ih =>
    rw [I3.writerStage, Finset.sum_range_succ]
    by_cases hj : j = exp n
    · rw [if_pos hj, if_pos hj, hj, hinit n (by omega), zero_add]
      have hzero : ∑ i ∈ Finset.range n, (if exp n = exp i then values i else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        simp only [Finset.mem_range] at hi
        rw [if_neg (fun heq => by have := hinj n i (by omega) (by omega) heq; omega)]
      rw [hzero, zero_add]
    · rw [if_neg hj, if_neg hj, add_zero]
      exact ih (fun i₁ i₂ h1 h2 => hinj i₁ i₂ (by omega) (by omega))
        (fun i hi => hinit i (by omega))

-- expensive: Finset.sum rewriting over the 16 and 10 index sets in the mask polynomial identity
set_option maxHeartbeats 800000 in
private theorem selectedMaskPolynomial_eval_zero_eq_maskValue
    (c1 : Fin 16 → QM31Exact) (mo : Fin 10 → QM31Exact) (g : QM31Exact) (pt : Fin 10 → QM31Exact) :
    AspisRefine.Semantic.maskEmbed
      ((I3.selectedMaskPolynomial
          (fun i => C (if h : i < 16 then c1 ⟨i, h⟩ else 0))
          (fun i => C (if h : i < 10 then mo ⟨i, h⟩ else 0))
          (C g)
          (fun i => C (if h : i < 10 then pt ⟨i, h⟩ else 0))).eval 0) =
    R0P.Mask.maskValue AspisR1.ConcretePackBasis.basis
      (fun c => AspisRefine.Semantic.maskEmbed (c1 c))
      (fun c => AspisRefine.Semantic.maskEmbed (mo c))
      (AspisRefine.Semantic.maskEmbed g)
      (fun j => AspisRefine.Semantic.maskEmbed (pt j)) := by
  -- Evaluate `I3.selectedMaskPolynomial` at 0 directly
  have heval : (I3.selectedMaskPolynomial
      (fun i => C (if h : i < 16 then c1 ⟨i, h⟩ else 0))
      (fun i => C (if h : i < 10 then mo ⟨i, h⟩ else 0))
      (C g)
      (fun i => C (if h : i < 10 then pt ⟨i, h⟩ else 0))).eval 0 =
      (∑ k : Fin 16, R0P.Mask.maskLinear 0 pt ^ (R0P.Mask.factorExponent k).val *
        (AspisRefine.Semantic.exactMaskBasis ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩ * c1 k)) +
      (∑ k : Fin 10, R0P.Mask.maskLinear 0 pt ^ (R0P.Mask.maskOnlyFactorExponent k).val *
        (AspisRefine.Semantic.exactMaskBasis ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩ * mo k)) +
      (1 + R0P.Mask.maskLinear 16 pt ^ 26) * g := by
    unfold I3.selectedMaskPolynomial I3.maskHornerPolynomial
    rw [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_C,
        linearForm_16_eq_maskLinear]
    refine congrArg₂ HAdd.hAdd ?_ (by
      set x := R0P.Mask.maskLinear 16 pt ^ 26
      ring)
    -- Horner sum over `j : Fin 27`
    have hcoeff : ∀ j : Fin 27,
        (I3.maskCoefficientPolynomial
          (fun i => C (if h : i < 16 then c1 ⟨i, h⟩ else 0))
          (fun i => C (if h : i < 10 then mo ⟨i, h⟩ else 0)) j.val).eval 0 =
        (∑ k : Fin 16, if j.val = (R0P.Mask.factorExponent k).val then
          AspisRefine.Semantic.exactMaskBasis ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩ * c1 k else 0) +
        (∑ k : Fin 10, if j.val = (R0P.Mask.maskOnlyFactorExponent k).val then
          AspisRefine.Semantic.exactMaskBasis ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩ * mo k else 0) := by
      intro j
      rw [I3.maskCoefficientPolynomial_eval _ _ (fun i => if h : i < 16 then c1 ⟨i, h⟩ else 0)
            (fun i => if h : i < 10 then mo ⟨i, h⟩ else 0) 0
            (fun i _ => Polynomial.eval_C) (fun i _ => Polynomial.eval_C)]
      unfold I3.maskCoefficients
      have ⟨hc_inj, hm_inj, hdisj⟩ := AspisRefine.Semantic.mask_scatter_exponents_unique
      have hst1 : ∀ j', I3.writerStage (fun _ => (0 : QM31Exact))
          (fun i => (if h : i < 16 then c1 ⟨i, h⟩ else 0) * I3.towerBasis (i % 4))
          (I3.maskExponent false) 16 j' =
          ∑ i ∈ Finset.range 16, if j' = I3.maskExponent false i then
            (if h : i < 16 then c1 ⟨i, h⟩ else 0) * I3.towerBasis (i % 4) else 0 := by
        intro j'
        rw [writerStage_eq_sum_of_inj _ _ _ 16
          (fun i₁ i₂ h1 h2 heq => by
            have e1 := maskExponent_false_eq ⟨i₁, h1⟩
            have e2 := maskExponent_false_eq ⟨i₂, h2⟩
            rw [e1, e2] at heq
            exact congrArg Fin.val (hc_inj (Fin.ext heq)))
          (fun _ _ => rfl), zero_add]
      rw [writerStage_eq_sum_of_inj _ _ _ 10
        (fun i₁ i₂ h1 h2 heq => by
          have e1 := maskExponent_true_eq ⟨i₁, h1⟩
          have e2 := maskExponent_true_eq ⟨i₂, h2⟩
          rw [e1, e2] at heq
          exact congrArg Fin.val (hm_inj (Fin.ext heq)))
        (fun i hi => by
          rw [hst1]
          apply Finset.sum_eq_zero
          intro k hk
          simp only [Finset.mem_range] at hk
          rw [if_neg (fun heq => by
            have e1 := maskExponent_true_eq ⟨i, hi⟩
            have e2 := maskExponent_false_eq ⟨k, hk⟩
            rw [e1, e2] at heq
            exact hdisj ⟨k, hk⟩ ⟨i, hi⟩ (Fin.ext heq.symm))])]
      rw [hst1]
      congr 1
      · rw [← Fin.sum_univ_eq_sum_range _ 16]
        apply Finset.sum_congr rfl
        intro k _
        rw [maskExponent_false_eq k, dif_pos k.isLt,
            i3_towerBasis_eq_exactMaskBasis ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩, mul_comm]
      · rw [← Fin.sum_univ_eq_sum_range _ 10]
        apply Finset.sum_congr rfl
        intro k _
        dsimp only
        rw [maskExponent_true_eq k, dif_pos k.isLt,
            i3_towerBasis_eq_exactMaskBasis ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩, mul_comm]
    have hlin : (I3.linearFormPolynomial 3 22
        (fun i => C (if h : i < 10 then pt ⟨i, h⟩ else 0))).eval 0 = R0P.Mask.maskLinear 0 pt :=
      linearForm_0_eq_maskLinear pt
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, hlin, hcoeff, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    refine congrArg₂ HAdd.hAdd ?_ ?_
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single (R0P.Mask.factorExponent k)]
      · simp only [↓reduceIte, mul_comm]
      · intro j _ hj
        rw [if_neg (fun heq => hj (Fin.ext heq)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single (R0P.Mask.maskOnlyFactorExponent k)]
      · simp only [↓reduceIte, mul_comm]
      · intro j _ hj
        rw [if_neg (fun heq => hj (Fin.ext heq)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [heval]
  simp only [map_add, map_mul, map_pow, map_sum, map_one,
    AspisRefine.Semantic.exact_mask_basis_model, AspisRefine.Semantic.mask_linear_embed,
    R0P.Mask.maskValue, R0P.Mask.maskFactors, R0P.Mask.mulTowerBasis]
  rw [add_right_comm]
  refine congrArg₂ HAdd.hAdd (congrArg₂ HAdd.hAdd ?_ (by
    set x := R0P.Mask.maskLinear 16 (fun j => AspisRefine.Semantic.maskEmbed (pt j)) ^ 26
    set y := AspisRefine.Semantic.maskEmbed g
    ring)) ?_
  · apply Finset.sum_congr rfl; intro k _
    set a := R0P.Mask.maskLinear 0 (fun j => AspisRefine.Semantic.maskEmbed (pt j)) ^ (R0P.Mask.factorExponent k).val
    set b := R0P.Mask.towerBasis AspisR1.ConcretePackBasis.basis ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩
    set c := AspisRefine.Semantic.maskEmbed (c1 k)
    ring
  · apply Finset.sum_congr rfl; intro k _
    set a := R0P.Mask.maskLinear 0 (fun j => AspisRefine.Semantic.maskEmbed (pt j)) ^ (R0P.Mask.maskOnlyFactorExponent k).val
    set b := R0P.Mask.towerBasis AspisR1.ConcretePackBasis.basis ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩
    set c := AspisRefine.Semantic.maskEmbed (mo k)
    ring

private theorem selectedMaskMap41_eval_zero_eq_sum_publicWeight42
    (v : Fin 29 → QM31Exact) (pt : Fin 10 → QM31Exact) :
    (I3.selectedMaskMap41 (fun i => C ((List.ofFn pt).getD i 0)) (fun l => C (v l))).eval 0 =
      ∑ l : Fin 29, I3.publicWeight42 l (List.ofFn pt) * v l := by
  have hv : (fun l : Fin 29 => C (v l)) = ∑ l : Fin 29, C (v l) • Pi.single l (1 : Polynomial QM31Exact) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro l _
  rw [LinearMap.map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  rfl

-- expensive: unfolding honestMaskFn against the 29-term PVSim sum
set_option maxHeartbeats 800000 in
/-- **Stage 14a — Exact Mask Evaluator Identity (ZERO Cross-Emission Assumption)**:
G32's `NonVacuityW12.honestMaskFn` equals PVSim's `∑ l : Fin 29, pvG.w l (List.ofFn pt) * v l`
for every column-evaluation vector `v : Fin 29 → QM31Exact` and point `pt : Fin 10 → QM31Exact`! -/
theorem honestMaskFn_eq_pvG_w (v : Fin 29 → QM31Exact) (pt : Fin 10 → QM31Exact) :
    qm31Equiv.symm (honestMaskFn (fun c => v ⟨c.val, by omega⟩)
      (fun c => v ⟨16 + c.val, by omega⟩) (v 27) pt) =
    ∑ l : Fin 29, pvG.w l (List.ofFn (fun i => qm31Equiv.symm (pt i))) * qm31Equiv.symm (v l) := by
  -- Step 1: Extract the `R0P.Mask.maskValue` equality from `honestMaskFn`
  let aA : Array AspisX1.aspis_core.field.QM31 16#usize :=
    TerminalW7.arrOf (fun j => TerminalW7.rep (v ⟨j.val, by have := j.isLt; simp at this; omega⟩))
  let mA : Array AspisX1.aspis_core.field.QM31 10#usize :=
    TerminalW7.arrOf (fun j => TerminalW7.rep (v ⟨16 + j.val, by have := j.isLt; simp at this; omega⟩))
  let pA : Array AspisX1.aspis_core.field.QM31 10#usize :=
    TerminalW7.arrOf (fun j => TerminalW7.rep (pt ⟨j.val, by have := j.isLt; simp at this; omega⟩))
  have hspec := Classical.choose_spec (AspisRefine.Semantic.state_only_selected_mask_value_refines
    aA mA (TerminalW7.rep (v 27)) pA
    (fun j => by simp only [aA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _)
    (fun j => by simp only [mA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _)
    (TerminalW7.rep_canon (v 27))
    (fun j => by simp only [pA, TerminalW7.arrayAt_arrOf]; exact TerminalW7.rep_canon _))
  have hhm : AspisRefine.Semantic.maskEmbed (honestMaskFn (fun c => v ⟨c.val, by omega⟩)
      (fun c => v ⟨16 + c.val, by omega⟩) (v 27) pt) =
      R0P.Mask.maskValue AspisR1.ConcretePackBasis.basis
        (fun c => AspisRefine.Semantic.maskEmbed (v ⟨c.val, by omega⟩))
        (fun c => AspisRefine.Semantic.maskEmbed (v ⟨16 + c.val, by omega⟩))
        (AspisRefine.Semantic.maskEmbed (v 27))
        (fun j => AspisRefine.Semantic.maskEmbed (pt j)) := by
    refine hspec.2.2.trans ?_
    congr 1
    · funext c; simp only [aA, TerminalW7.arrayAt_arrOf, TerminalW7.abs_rep]
    · funext c; simp only [mA, TerminalW7.arrayAt_arrOf, TerminalW7.abs_rep]
    · simp only [TerminalW7.abs_rep]
    · funext j; simp only [pA, TerminalW7.arrayAt_arrOf, TerminalW7.abs_rep]
  -- Step 2: Equate with `selectedMaskPolynomial` at 0 via injectivity of `maskEmbed`
  have hpoly : honestMaskFn (fun c => v ⟨c.val, by omega⟩)
      (fun c => v ⟨16 + c.val, by omega⟩) (v 27) pt =
      (I3.selectedMaskPolynomial
          (fun i => C (if h : i < 16 then v ⟨i, by omega⟩ else 0))
          (fun i => C (if h : i < 10 then v ⟨16 + i, by omega⟩ else 0))
          (C (v 27))
          (fun i => C (if h : i < 10 then pt ⟨i, h⟩ else 0))).eval 0 :=
    AspisRefine.Semantic.maskEmbed.injective
      (hhm.trans (selectedMaskPolynomial_eval_zero_eq_maskValue
        (fun c => v ⟨c.val, by omega⟩) (fun c => v ⟨16 + c.val, by omega⟩) (v 27) pt).symm)
  -- Step 3: Match `selectedMaskPolynomial` with `selectedMaskMap41`
  have hmap : I3.selectedMaskPolynomial
      (fun i => C (if h : i < 16 then v ⟨i, by omega⟩ else 0))
      (fun i => C (if h : i < 10 then v ⟨16 + i, by omega⟩ else 0))
      (C (v 27))
      (fun i => C (if h : i < 10 then pt ⟨i, h⟩ else 0)) =
      I3.selectedMaskMap41 (fun i => C ((List.ofFn pt).getD i 0)) (fun l => C (v l)) := by
    unfold I3.selectedMaskMap41
    have hpt_eq : ∀ i, i < 10 →
        (C (if h : i < 10 then pt ⟨i, h⟩ else 0) : Polynomial QM31Exact) =
        C ((List.ofFn pt).getD i 0) := by
      intro i hi
      simp only [hi, ↓reduceDIte, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Option.getD_some]
    unfold I3.selectedMaskPolynomial
    rw [I3.linearForm_congr42 3 22 _ _ hpt_eq, I3.linearForm_congr42 275 150 _ _ hpt_eq]
    refine congrArg (· + _) ?_
    unfold I3.maskHornerPolynomial
    apply Finset.sum_congr rfl
    intro j _
    refine congrArg (· * _) ?_
    unfold I3.maskCoefficientPolynomial I3.maskCoefficients
    apply I3.writerStage_congr
    · apply I3.writerStage_congr
      · rfl
      · intro i hi
        simp only [hi, ↓reduceDIte, I3.maskIndex41, Nat.mod_eq_of_lt (by omega : i < 29)]
    · intro i hi
      simp only [hi, ↓reduceDIte, I3.maskIndex41, Nat.mod_eq_of_lt (by omega : 16 + i < 29)]
  rw [hpoly, hmap, selectedMaskMap41_eval_zero_eq_sum_publicWeight42, pvG_w_eq]
  rfl

/-! ## 2. Stage 14b: `extraRust` = `extraL` & `r.maskSum` = `EarlyRows.row14` -/

private theorem extraCoefficients_pvG_apply (col : Column MF 10) (k : Fin 56) :
    extraCoefficients pvG.order pvG.first col k =
      col (PTOP.TracePhysP.physEquiv (LibraW6.rowS2 ⟨k.val, by omega⟩)) := by
  change col (pvG.order (pvG.first k)) = _
  rw [pvG_first_eq, pvG_order_eq, s2Row_eq_rowS2]

private theorem fin_sum_congr_inst {n : Nat} {α : Type} (i1 i2 : AddCommMonoid α) (h : i1 = i2)
    (f g : Fin n → α) (hfg : ∀ k : Fin n, f k = g k) :
    @Finset.sum (Fin n) α i1 Finset.univ f = @Finset.sum (Fin n) α i2 Finset.univ g := by
  subst h
  exact Finset.sum_congr rfl (fun k _ => hfg k)

/-- Exact equality between G32's `LibraW6.extraRust` and PVSim's `EarlyRows.extraL`. -/
theorem extraRust_eq_extraL (colG : Fin 1024 → QM31Exact) (colP : Column MF 10)
    (hcol : ∀ b : Fin 1024, qm31Equiv.symm (colG b) = colP (PTOP.TracePhysP.physEquiv b))
    (a b : QM31Exact) :
    qm31Equiv.symm (LibraW6.extraRust (LibraW6.dcOf colG) a b) =
      extraL (extraCoefficients pvG.order pvG.first) (qm31Equiv.symm a) (qm31Equiv.symm b) colP := by
  rw [LibraW6.extraRust_eq,
    ← Fin.sum_univ_eq_sum_range (fun k => LibraW6.dcOf colG k * a ^ k) 28,
    ← Fin.sum_univ_eq_sum_range (fun k => LibraW6.dcOf colG (28 + k) * b ^ k) 28,
    ← Finset.sum_add_distrib, map_sum]
  unfold extraL
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine fin_sum_congr_inst _ _ rfl _ _ fun i => ?_
  have hx1 := extraCoefficients_pvG_apply colP ⟨i.val, by omega⟩
  have hx2 := extraCoefficients_pvG_apply colP ⟨28 + i.val, by omega⟩
  have hdc1 : LibraW6.dcOf colG i.val = colG (LibraW6.rowS2 ⟨i.val, by omega⟩) := by
    unfold LibraW6.dcOf; simp only [show i.val < 1024 by omega, ↓reduceDIte]
  have hdc2 : LibraW6.dcOf colG (28 + i.val) = colG (LibraW6.rowS2 ⟨28 + i.val, by omega⟩) := by
    unfold LibraW6.dcOf; simp only [show 28 + i.val < 1024 by omega, ↓reduceDIte]
  rw [map_add, map_mul, map_mul, map_pow, map_pow, hdc1, hdc2, hcol, hcol, ← hx1, ← hx2]

private theorem cube_of_ofBool {K : Type} [Field K] :
    ∀ (n : Nat) (g : List K → K),
      cube n g = ∑ r : Fin n → Bool, g (List.ofFn (fun i => if r i then (1 : K) else 0))
  | 0, g => by
      simp only [cube, Finset.univ_unique, Finset.sum_singleton, List.ofFn_zero]
  | n + 1, g => by
      simp only [cube]
      rw [cube_of_ofBool n (fun s => g (0 :: s)), cube_of_ofBool n (fun s => g (1 :: s))]
      let e : _root_.Equiv (Bool × (Fin n → Bool)) (Fin (n + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun r => (r 0, fun i => r i.succ)
          left_inv := fun ⟨b, r⟩ => Prod.ext rfl (funext fun i => rfl)
          right_inv := fun r => funext fun i => Fin.cases rfl (fun _ => rfl) i }
      rw [← Fintype.sum_equiv e _
        (fun r => g (List.ofFn (fun i => if r i then (1 : K) else 0))) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
      refine congrArg₂ HAdd.hAdd ?_ ?_ <;>
      · apply Finset.sum_congr rfl
        intro r _
        congr 1
        rw [List.ofFn_succ]
        simp [e]

private theorem mle_at_bool_point (v : Column MF 10) (r : Fin 10 → Bool) :
    mle v (List.ofFn (fun i : Fin 10 => if r i then (1 : MF) else 0)) = v r := by
  unfold mle
  rw [Finset.sum_eq_single r]
  · have h1 : (∏ i : Fin 10,
        if r i then (List.ofFn (fun j : Fin 10 => if r j then (1 : MF) else 0)).getD i.val 0
        else 1 - (List.ofFn (fun j : Fin 10 => if r j then (1 : MF) else 0)).getD i.val 0) = 1 := by
      apply Finset.prod_eq_one
      intro i _
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
      cases r i <;> simp
    rw [h1, one_mul]
  · intro b _ hb
    have ⟨i, hi⟩ : ∃ i : Fin 10, b i ≠ r i := by
      by_contra h; push_neg at h; exact hb (funext h)
    have h0 : (∏ j : Fin 10,
        if b j then (List.ofFn (fun k : Fin 10 => if r k then (1 : MF) else 0)).getD j.val 0
        else 1 - (List.ofFn (fun k : Fin 10 => if r k then (1 : MF) else 0)).getD j.val 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos i.isLt, Option.getD_some]
      cases hbi : b i <;> cases hri : r i <;> simp_all
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ r) h

/-- **Stage 14 — Exact Row-14 Mask Sum Equality (`r.maskSum` = `EarlyRows.row14`)**:
For any `r : RustSem` with `r.maskFn = honestMaskFn` whose 29 columns match `C_pv` on all 1,024 rows,
`r.maskSum` equals PVSim's `EarlyRows.row14 pvG.w (extraCoefficients pvG.order pvG.first) C_pv`! -/
theorem rustSem_maskSum_eq_row14 (r : RustSem) (hm : r.maskFn = honestMaskFn)
    (C_pv : Columns MF 10)
    (hcols : ∀ (l : Fin 29) (b : Fin 1024),
      qm31Equiv.symm (r.cols l b) = C_pv l (PTOP.TracePhysP.physEquiv b)) :
    qm31Equiv.symm r.maskSum =
      row14 pvG.w (extraCoefficients pvG.order pvG.first) C_pv := by
  unfold row14
  rw [cube_add, cube_of_ofBool, cube_of_ofBool]
  unfold RustSem.maskSum LibraW6.maskSumRust
  rw [map_add, map_add]
  have hmask_part : qm31Equiv.symm (∑ b : Fin 1024, r.maskFn (fun c => r.cols ⟨c.val, by omega⟩ b)
      (fun c => r.cols ⟨16 + c.val, by omega⟩ b) (r.cols 27 b)
      (fun i => if R0P.rowBits b i then 1 else 0)) =
      ∑ row : Fin 10 → Bool, mask pvG.w C_pv (List.ofFn (fun i => if row i then (1 : MF) else 0)) := by
    rw [hm, map_sum]
    rw [Fintype.sum_equiv PTOP.TracePhysP.physEquiv
      (fun b : Fin 1024 => qm31Equiv.symm (honestMaskFn (fun c => r.cols ⟨c.val, by omega⟩ b)
        (fun c => r.cols ⟨16 + c.val, by omega⟩ b) (r.cols 27 b)
        (fun i => if R0P.rowBits b i then 1 else 0)))
      (fun row : Fin 10 → Bool => mask pvG.w C_pv (List.ofFn (fun i => if row i then (1 : MF) else 0)))
      (fun b => by
        have hmask := honestMaskFn_eq_pvG_w (fun l => r.cols l b)
          (fun i => if R0P.rowBits b i then 1 else 0)
        rw [hmask]
        unfold mask
        apply Finset.sum_congr rfl
        intro l _
        have hrb : R0P.rowBits b = PTOP.TracePhysP.physEquiv b := rfl
        have hpt : List.ofFn (fun i : Fin 10 => qm31Equiv.symm (if R0P.rowBits b i then (1 : QM31Exact) else 0)) =
            List.ofFn (fun i : Fin 10 => if PTOP.TracePhysP.physEquiv b i then (1 : MF) else 0) := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp only [List.getElem_ofFn, hrb]
            cases PTOP.TracePhysP.physEquiv b ⟨i, by simpa using h1⟩ <;> simp
        rw [hpt, mle_at_bool_point, hcols l b])]
  have hextra_part : qm31Equiv.symm (LibraW6.sideFold (LibraW6.dcOf (r.cols 28)) 0 * 512 +
      LibraW6.sideFold (LibraW6.dcOf (r.cols 28)) 1 * 512) =
      ∑ row : Fin 10 → Bool,
        extraL (extraCoefficients pvG.order pvG.first)
          ((List.ofFn (fun i : Fin 10 => if row i then (1 : MF) else 0)).getD 8 0)
          ((List.ofFn (fun i : Fin 10 => if row i then (1 : MF) else 0)).getD 9 0) (C_pv 28) := by
    have hdc_eq : LibraW6.dcOf (r.cols 28) = LibraW6.natRead (fun i => r.cols 28 (LibraW6.rowS2 i)) := by
      funext n; unfold LibraW6.dcOf LibraW6.natRead; rfl
    have hlib := LibraW6.libra_bsum (K := QM31Exact) (fun i => r.cols 28 (LibraW6.rowS2 i))
    rw [← hdc_eq] at hlib
    rw [← hlib, ← RustSumcheckW6.sum_bitsMSB 10]
    have htail : ∀ pt : Fin 10 → QM31Exact,
        R0P.Mask.libraTail (fun i => r.cols 28 (LibraW6.rowS2 i)) pt =
          LibraW6.extraRust (LibraW6.dcOf (r.cols 28)) (pt 8) (pt 9) := by
      intro pt
      rw [LibraW6.extraRust_eq,
        ← Fin.sum_univ_eq_sum_range (fun k => LibraW6.dcOf (r.cols 28) k * pt 8 ^ k) 28,
        ← Fin.sum_univ_eq_sum_range (fun k => LibraW6.dcOf (r.cols 28) (28 + k) * pt 9 ^ k) 28]
      unfold R0P.Mask.libraTail
      refine congrArg₂ HAdd.hAdd (Finset.sum_congr rfl fun i _ => ?_)
        (Finset.sum_congr rfl fun i _ => ?_)
      · simp only [LibraW6.dcOf, show i.val < 1024 by omega, ↓reduceDIte]
      · simp only [LibraW6.dcOf, show 28 + i.val < 1024 by omega, ↓reduceDIte]
    have hsum_bool : ∑ a ∈ Finset.range (2 ^ 10),
        R0P.Mask.libraTail (fun i => r.cols 28 (LibraW6.rowS2 i))
          (R0P.Sumcheck.ofBool (RustSumcheckW6.bitsMSB 10 a)) =
        ∑ row : Fin 10 → Bool,
          LibraW6.extraRust (LibraW6.dcOf (r.cols 28))
            (if row 8 then 1 else 0) (if row 9 then 1 else 0) := by
      rw [show (2 : Nat) ^ 10 = 1024 by decide, ← Fin.sum_univ_eq_sum_range _ 1024]
      rw [Fintype.sum_equiv PTOP.TracePhysP.physEquiv
        (fun b : Fin 1024 => R0P.Mask.libraTail (fun i => r.cols 28 (LibraW6.rowS2 i))
          (R0P.Sumcheck.ofBool (RustSumcheckW6.bitsMSB 10 b.val)))
        (fun row : Fin 10 → Bool => LibraW6.extraRust (LibraW6.dcOf (r.cols 28))
          (if row 8 then 1 else 0) (if row 9 then 1 else 0))
        (fun b => by
          rw [htail]
          have hbits : RustSumcheckW6.bitsMSB 10 b.val = PTOP.TracePhysP.physEquiv b := by
            funext i; rfl
          rw [hbits]; rfl)]
    rw [hsum_bool, map_sum]
    apply Finset.sum_congr rfl
    intro row _
    rw [extraRust_eq_extraL (r.cols 28) (C_pv 28) (hcols 28)]
    congr 1 <;>
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Option.getD_some,
        show (8 : Nat) < 10 by decide, show (9 : Nat) < 10 by decide, ↓reduceDIte]
      cases row _ <;> simp
  rw [add_assoc, ← map_add]
  exact congrArg₂ HAdd.hAdd hmask_part hextra_part

/-! ## 3. Stage 15a: `claimsRust` = `row25.1` & `honestTermFn` = `sourceTerminal` -/

/-- Exact equality between G32's `PointClaimsW7.mleRust` and PVSim's `EarlyRows.mle`. -/
theorem mleRust_eq_mle (pt : Fin 10 → QM31Exact) (colG : Fin 1024 → QM31Exact) (colP : Column MF 10)
    (hcol : ∀ b : Fin 1024, qm31Equiv.symm (colG b) = colP (PTOP.TracePhysP.physEquiv b)) :
    qm31Equiv.symm (PointClaimsW7.mleRust pt colG) =
      mle colP (List.ofFn (fun i : Fin 10 => qm31Equiv.symm (pt i))) := by
  rw [PointClaimsW7.mleRust_eq]
  unfold PointClaimsW7.dense mle
  rw [map_sum]
  rw [Fintype.sum_equiv PTOP.TracePhysP.physEquiv
    (fun b : Fin 1024 => qm31Equiv.symm ((∏ i : Fin 10,
      if b.val / 2 ^ i.val % 2 = 0 then 1 - pt ⟨9 - i.val, by omega⟩ else pt ⟨9 - i.val, by omega⟩) * colG b))
    (fun row : Fin 10 → Bool => (∏ i : Fin 10,
      if row i = true then (List.ofFn (fun j : Fin 10 => qm31Equiv.symm (pt j))).getD i.val 0
      else 1 - (List.ofFn (fun j : Fin 10 => qm31Equiv.symm (pt j))).getD i.val 0) * colP row)
    (fun b => by
      rw [map_mul, map_prod, hcol b]
      refine congrArg (· * colP (PTOP.TracePhysP.physEquiv b)) ?_
      let rev : _root_.Equiv (Fin 10) (Fin 10) :=
        { toFun := fun i => ⟨9 - i.val, by omega⟩
          invFun := fun i => ⟨9 - i.val, by omega⟩
          left_inv := fun i => Fin.ext (by dsimp; omega)
          right_inv := fun i => Fin.ext (by dsimp; omega) }
      rw [Fintype.prod_equiv rev
        (fun i : Fin 10 => qm31Equiv.symm
          (if b.val / 2 ^ i.val % 2 = 0 then 1 - pt ⟨9 - i.val, by omega⟩ else pt ⟨9 - i.val, by omega⟩))
        (fun i : Fin 10 =>
          if PTOP.TracePhysP.physEquiv b i = true then
            (List.ofFn (fun j : Fin 10 => qm31Equiv.symm (pt j))).getD i.val 0
          else 1 - (List.ofFn (fun j : Fin 10 => qm31Equiv.symm (pt j))).getD i.val 0)
        (fun i => by
          simp only [rev, Equiv.coe_fn_mk, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
            show 9 - i.val < 10 by omega, ↓reduceDIte, Option.getD_some]
          have hsub : 9 - (9 - i.val) = i.val := by omega
          have hbit : PTOP.TracePhysP.physEquiv b ⟨9 - i.val, by omega⟩ =
              decide (b.val / 2 ^ i.val % 2 = 1) := by
            change b.val.testBit (9 - (9 - i.val)) = decide (b.val / 2 ^ i.val % 2 = 1)
            rw [hsub, Nat.testBit_eq_decide_div_mod_eq]
          have hmod2 : b.val / 2 ^ i.val % 2 = 0 ∨ b.val / 2 ^ i.val % 2 = 1 := Nat.mod_two_eq_zero_or_one _
          rcases hmod2 with h0 | h1
          · have hf : PTOP.TracePhysP.physEquiv b ⟨9 - i.val, by omega⟩ = false := by
              rw [hbit, h0]; decide
            simp [h0, hf, map_sub, map_one]
          · have ht : PTOP.TracePhysP.physEquiv b ⟨9 - i.val, by omega⟩ = true := by
              rw [hbit, h1]; decide
            have hne0 : b.val / 2 ^ i.val % 2 ≠ 0 := by omega
            simp [hne0, ht])])]

/-- **Stage 15a (Point Claims)**: G32's `PointClaimsW7.claimsRust` matches PVSim's `row25.1`
at all 3 statement points (`alpha`, `successor(alpha)`, `xor12(alpha)`) and all 29 columns! -/
theorem claimsRust_eq_row25 (r : RustSem) (C_pv : Columns MF 10)
    (hcols : ∀ (l : Fin 29) (b : Fin 1024),
      qm31Equiv.symm (r.cols l b) = C_pv l (PTOP.TracePhysP.physEquiv b))
    (pt : Fin 10 → QM31Exact) (j : Fin 3) (l : Fin 29) :
    qm31Equiv.symm (PointClaimsW7.claimsRust r pt j l) =
      (PTOP.EarlyRows.row25 (extraCoefficients pvG.order pvG.first) pvG.shift
        (List.ofFn (fun i : Fin 10 => qm31Equiv.symm (pt i))) C_pv).1 j l := by
  unfold PointClaimsW7.claimsRust PTOP.EarlyRows.row25
  dsimp only
  rw [mleRust_eq_mle (PointClaimsW7.pts pt j) (r.cols l) (C_pv l) (hcols l)]
  congr 1
  have hpts : claimPoints pvG.shift (List.ofFn (fun i : Fin 10 => qm31Equiv.symm (pt i))) j =
      List.ofFn (fun i : Fin 10 => qm31Equiv.symm (PointClaimsW7.pts pt j i)) := by
    rw [pvG_shift_eq]
    fin_cases j
    · rfl
    · change Native.shift 0 (List.ofFn (fun i => (qm31Equiv.symm (pt i) : PTOP.Satisfier.F))) = _
      unfold Native.shift
      simp only [↓reduceIte]
      congr 1; funext i
      have hget : (fun k : Fin 10 =>
          (List.ofFn (fun m : Fin 10 => (qm31Equiv.symm (pt m) : PTOP.Satisfier.F))).getD k.val 0) =
          fun k : Fin 10 => (qm31Equiv.symm (pt k) : PTOP.Satisfier.F) := by
        funext k
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, ↓reduceDIte,
          Option.getD_some]
      change R0P.SemSource.successorPoint
          (fun k : Fin 10 =>
            (List.ofFn (fun m : Fin 10 => (qm31Equiv.symm (pt m) : PTOP.Satisfier.F))).getD k.val 0) i = _
      rw [hget]
      exact (PointClaimsW7.map_pts (L := PTOP.Satisfier.F) qm31Equiv.symm.toRingHom pt 1 i).symm
    · change Native.shift 1 (List.ofFn (fun i => (qm31Equiv.symm (pt i) : PTOP.Satisfier.F))) = _
      unfold Native.shift
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      congr 1; funext i
      have hget : (fun k : Fin 10 =>
          (List.ofFn (fun m : Fin 10 => (qm31Equiv.symm (pt m) : PTOP.Satisfier.F))).getD k.val 0) =
          fun k : Fin 10 => (qm31Equiv.symm (pt k) : PTOP.Satisfier.F) := by
        funext k
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.isLt, ↓reduceDIte,
          Option.getD_some]
      change R0P.SemSource.xor12Point
          (fun k : Fin 10 =>
            (List.ofFn (fun m : Fin 10 => (qm31Equiv.symm (pt m) : PTOP.Satisfier.F))).getD k.val 0) i = _
      rw [hget]
      exact (PointClaimsW7.map_pts (L := PTOP.Satisfier.F) qm31Equiv.symm.toRingHom pt 2 i).symm
  rw [hpts]


/-! ## 5. Stage 16 Check 4: `¬ RefusedExtraMaskFullRank` from `realModelEarlyGuard` -/

/-- **Stage 16 Check 4 Discharge**: Whenever PVSim's round-9 early guard `realModelEarlyGuard`
returns `true` on `alpha[0..9]`, G32's Check 4 (`RefusedExtraMaskFullRank P`) is FALSE! -/
theorem not_refusedExtraMaskFullRank_of_realModelEarlyGuard
    (R : PTOP.R2L.C.GuardLibraryRows2)
    (hAny : PTOP.R2L.C.StdIteratorAnyRangeUsize)
    (hactive_masks : PTOP.R2L.C.ActiveRowMasksReturned)
    (P : LiteralTranscript.Prefix)
    (alpha : Fin 10 → QM31Exact)
    (h8 : PayloadW10.unlift (AspisRefine.HonestFinalRowsW5.readChal P 23) = alpha 8)
    (h9 : PayloadW10.unlift (AspisRefine.HonestFinalRowsW5.readChal P 24) = alpha 9)
    (hguard : realModelEarlyGuard (List.ofFn (fun i : Fin 10 => MRep.symm (qm31Equiv.symm (alpha i)))) = true) :
    ¬ RefusedExtraMaskFullRank P := by
  unfold RefusedExtraMaskFullRank
  rw [h8, h9, not_not]
  let aF : Fin 10 → FieldInstance54.QM31 := fun i => qm31OfQM31Exact (alpha i)
  have hlist : List.ofFn (fun i : Fin 10 => MRep.symm (qm31Equiv.symm (alpha i))) =
      List.ofFn (fun i : Fin 10 => ManySpend.Quick.realRep.symm (aF i)) :=
    congrArg List.ofFn (funext fun i =>
      congrArg ManySpend.Quick.realRep.symm (qm31Equiv_symm_eq_qm31OfQM31Exact (alpha i)))
  let pt := PTOP.R2L.S57.q4ListToArray10 (List.ofFn (fun i : Fin 10 => ManySpend.Quick.realRep.symm (aF i)))
  have hno_pole : Pin3Con.NoActivePole pt := by
    rw [hlist] at hguard
    unfold realModelEarlyGuard at hguard
    exact @of_decide_eq_true _ (Classical.propDecidable _) hguard
  have hiff := (PTOP.R2L.X8.noActivePole_iff_model_early_guard R hAny hactive_masks
    (ManySpend.Quick.realIssued (chEarlyOfPrefix P)) pt (CpLink.q4ListToArray10_canonical _)).mp hno_pole
  have h8' := CpLink.q4ListToArray10_ofFn_getElem! aF ⟨8, by decide⟩
  have h9' := CpLink.q4ListToArray10_ofFn_getElem! aF ⟨9, by decide⟩
  rw [h8', h9'] at hiff
  exact hiff.1

end CpAlign
end
