import QuickRealSatisfier
import AspisRefusalGenericG33

/-! # G33: Refusal Probability Bounds on Frozen Pin (`pin3`)

Instantiates the generic counting and algebraic lemmas of `AspisRefusalGenericG33` directly on
the frozen `pin3` guard definitions (`QuickRealSatisfier`, `PTOP.GuardModel`, `PTOP.EndLink`,
`FieldInstance54`):
1. `nonDegenerate_pin3_fail_fraction` & `not_nonDegenerateValues_iff`: `NonDegenerateValues` fails
   with fraction `≤ 2 / P^4`.
2. `g4c_pin3_iff_im_ne_zero` & `g4c_pin3_fail_fraction`: `PTOP.EndLink.G4c (matricesFixed c) ↔ c.gamma.im ≠ 0`,
   with exact failure fraction `1 / P^4` over `WideE`.
3. `eqCircle_pin3_fail_fraction`: rational circle sampler hits any fixed point with fraction `≤ 3 / P^4`.
4. `pole_pin3_fail_fraction_4096` & `pole_pin3_fail_fraction_1088`: pole test fails with fraction
   `≤ 4096 / P^4` (and `≤ 1088 / P^4` on 272 active rows).
5. `coset4_pin3_causes_g4e_f1_row_dup` & `coset4_pin3_fail_fraction`: a 4-coset collision in `queries`
   duplicates two rows of `G4e` `family = 1`'s interpolation matrix and occurs with fraction `≤ 693 / 262143`.
6. `perAttempt_refusal_bound_pin3`, `eightAttempt_product_bound_pin3`, `eightAttempt_seqCond_bound_pin3`:
   arithmetic-only lemmas on arbitrary `NNRat` parameters (NOT real-event refusal bounds;
   see G34 for the real-event theorem). -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false

noncomputable section
open scoped BigOperators

namespace AspisG33.Pin3

open FieldInstance54
open PTOP.GuardModel PTOP.EndLink
open ManySpend.Quick
open AspisG33.Generic

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

/-! ## 1. Equivalence `WideE ≃ QM31 × QM31` and `NonDegenerate` bound (`≤ 2 / P^4`) -/

def wideEquivProd : _root_.Equiv WideE (QM31 × QM31) where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem wideEquivProd_mul (x y : WideE) :
    wideEquivProd (x * y) = qmul wideU (wideEquivProd x) (wideEquivProd y) := by
  apply Prod.ext
  · change (x * y).re = x.re * y.re + wideU * x.im * y.im
    simp [mul_assoc]
  · change (x * y).im = x.re * y.im + x.im * y.re
    simp

theorem wideEquivProd_pow (x : WideE) (n : ℕ) :
    wideEquivProd (x ^ n) = qpow wideU (wideEquivProd x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, wideEquivProd_mul, ih, qpow]

theorem wideU_no_sq : ∀ t : QM31, t ^ 2 ≠ wideU := by
  intro t ht
  exact qm31_wideU_not_isSquare ⟨t, by simpa [sq] using ht.symm⟩

theorem not_nonDegenerateValues_iff (kappa alpha0 : WideE) :
    ¬ NonDegenerateValues kappa alpha0 ↔ kappa.im = 0 ∨ alpha0.im = 0 := by
  unfold NonDegenerateValues InQM31
  tauto

/-- Exact `pin3` refusal fraction for `NonDegenerateValues` (`kappa.im = 0 ∨ alpha0.im = 0`):
at most `2 / P^4` over `WideE × WideE`. -/
theorem nonDegenerate_pin3_fail_fraction :
    ((Finset.univ.filter (fun p : WideE × WideE => p.1.im = 0 ∨ p.2.im = 0)).card : NNRat) /
      (Fintype.card (WideE × WideE) : NNRat) ≤
      (2 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by
  let e : _root_.Equiv (WideE × WideE) ((QM31 × QM31) × (QM31 × QM31)) :=
    Equiv.prodCongr wideEquivProd wideEquivProd
  have hcard_filt :
      (Finset.univ.filter (fun p : WideE × WideE => p.1.im = 0 ∨ p.2.im = 0)).card =
      (Finset.univ.filter (fun p : (QM31 × QM31) × (QM31 × QM31) => p.1.2 = 0 ∨ p.2.2 = 0)).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact e.injective h
    · intro q hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  rw [hcard_filt, Fintype.card_congr e]
  have hK : 0 < Fintype.card QM31 := Fintype.card_pos
  have h := nonDegenerate_fail_fraction (K := QM31) hK
  rw [qm31_card, Nat.cast_pow] at h
  exact h

/-! ## 2. Exact `G4c` equivalence and refusal fraction (`1 / P^4`) -/

/-- Exact equivalence on `pin3`: `G4c (matricesFixed c)` holds iff `c.gamma.im ≠ 0`. -/
theorem g4c_pin3_iff_im_ne_zero {Ch : Type} (c : PTOP.GuardModel.Public Ch) :
    PTOP.EndLink.G4c (PTOP.GuardModel.matricesFixed c) ↔ c.gamma.im ≠ 0 := by
  unfold PTOP.EndLink.G4c PTOP.GuardModel.matricesFixed PTOP.GuardModel.matrices PTOP.GuardModel.pair
  dsimp only
  have h27 := wideEquivProd_pow c.gamma 27
  have h28 := wideEquivProd_pow c.gamma 28
  have h27_1 : (c.gamma ^ 27).re = (qpow wideU (wideEquivProd c.gamma) 27).1 := congrArg Prod.fst h27
  have h27_2 : (c.gamma ^ 27).im = (qpow wideU (wideEquivProd c.gamma) 27).2 := congrArg Prod.snd h27
  have h28_1 : (c.gamma ^ 28).re = (qpow wideU (wideEquivProd c.gamma) 28).1 := congrArg Prod.fst h28
  have h28_2 : (c.gamma ^ 28).im = (qpow wideU (wideEquivProd c.gamma) 28).2 := congrArg Prod.snd h28
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h27_1, h27_2, h28_1, h28_2]
  exact g4c_iff_im_ne_zero wideU wideU_no_sq (wideEquivProd c.gamma) 27

theorem g4c_det_eq_zero_iff (γ : WideE) :
    pair (γ ^ 27) 0 * pair (γ ^ 28) 1 - pair (γ ^ 27) 1 * pair (γ ^ 28) 0 = 0 ↔ γ.im = 0 := by
  have h27 := wideEquivProd_pow γ 27
  have h28 := wideEquivProd_pow γ 28
  have h27_1 : (γ ^ 27).re = (qpow wideU (wideEquivProd γ) 27).1 := congrArg Prod.fst h27
  have h27_2 : (γ ^ 27).im = (qpow wideU (wideEquivProd γ) 27).2 := congrArg Prod.snd h27
  have h28_1 : (γ ^ 28).re = (qpow wideU (wideEquivProd γ) 28).1 := congrArg Prod.fst h28
  have h28_2 : (γ ^ 28).im = (qpow wideU (wideEquivProd γ) 28).2 := congrArg Prod.snd h28
  have hne := g4c_iff_im_ne_zero wideU wideU_no_sq (wideEquivProd γ) 27
  dsimp only at hne
  change (γ ^ 27).re * (γ ^ 28).im - (γ ^ 27).im * (γ ^ 28).re = 0 ↔ γ.im = 0
  rw [h27_1, h27_2, h28_1, h28_2]
  exact not_iff_not.mp hne

/-- Exact `pin3` refusal fraction for `G4c`: `1 / P^4` over `WideE`. -/
theorem g4c_pin3_fail_fraction :
    ((Finset.univ.filter (fun γ : WideE =>
        pair (γ ^ 27) 0 * pair (γ ^ 28) 1 - pair (γ ^ 27) 1 * pair (γ ^ 28) 0 = 0)).card : NNRat) /
      (Fintype.card WideE : NNRat) =
      (1 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by
  have hfilt :
      Finset.univ.filter (fun γ : WideE =>
        pair (γ ^ 27) 0 * pair (γ ^ 28) 1 - pair (γ ^ 27) 1 * pair (γ ^ 28) 0 = 0) =
      Finset.univ.image (fun a : QM31 => (⟨a, 0⟩ : WideE)) := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g4c_det_eq_zero_iff]
    constructor
    · intro him
      exact ⟨γ.re, QuadraticAlgebra.ext rfl him.symm⟩
    · rintro ⟨a, rfl⟩
      rfl
  rw [hfilt, Finset.card_image_of_injective _ (fun a b h => congrArg QuadraticAlgebra.re h),
    Finset.card_univ, qm31_card, wide_card]
  have hP : ((FieldInstance54.P : NNRat) ^ 4) ≠ 0 := by
    unfold FieldInstance54.P; positivity
  rw [Nat.cast_pow, Nat.cast_pow]
  have h8 : (FieldInstance54.P : NNRat) ^ 8 = (FieldInstance54.P : NNRat) ^ 4 * (FieldInstance54.P : NNRat) ^ 4 := by
    ring
  rw [h8, div_eq_div_iff (mul_ne_zero hP hP) hP]
  ring

/-! ## 3. Equal Circle Points (`≤ 3 / P^4`) and Pole Test (`≤ 4096 / P^4`, `≤ 1088 / P^4`) -/

theorem two_ne_zero_qm31 : (2 : QM31) ≠ 0 := by
  intro h
  have h1 : (2 : QM31).re.re = (0 : QM31).re.re := congrArg (fun x : QM31 => x.re.re) h
  have h2 : (2 : M31) = 0 := h1
  exact absurd h2 (by decide)

theorem eqCircle_pin3_fail_fraction (fallback z₀ : QM31 × QM31) :
    ((Finset.univ.filter (fun t : QM31 => circleOf fallback t = z₀)).card : NNRat) /
      (Fintype.card QM31 : NNRat) ≤
      (3 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by
  have hcard : (Finset.univ.filter (fun t : QM31 => circleOf fallback t = z₀)).card ≤ 3 :=
    eqCircle_preimage_card_le_three two_ne_zero_qm31 fallback z₀
  rw [qm31_card, Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem pole_pin3_fail_fraction_4096 (bad : Finset QM31) (hbad : bad.card ≤ 4096) :
    (bad.card : NNRat) / (Fintype.card QM31 : NNRat) ≤
      (4096 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by
  rw [qm31_card, Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hbad) (by positivity)

theorem pole_pin3_fail_fraction_1088 (bad : Finset QM31) (hbad : bad.card ≤ 1088) :
    (bad.card : NNRat) / (Fintype.card QM31 : NNRat) ≤
      (1088 : NNRat) / ((FieldInstance54.P : NNRat) ^ 4) := by
  rw [qm31_card, Nat.cast_pow]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hbad) (by positivity)

/-! ## 4. 4-Coset Collision in `G4e` (`family = 1`) and `≤ 693 / 262143` Bound -/

/-- A 4-coset collision in `c.queries` duplicates rows `i` and `j` of `G4e` `family = 1`'s
interpolation matrix for every degree `d`. -/
theorem coset4_pin3_causes_g4e_f1_row_dup {Ch : Type} (c : PTOP.GuardModel.Public Ch)
    (i j : Fin 22) (heq : c.queries i / 4 = c.queries j / 4) :
    ∀ d : Nat, PTOP.GuardModel.interpolation c 1 d i = PTOP.GuardModel.interpolation c 1 d j := by
  intro d
  unfold PTOP.GuardModel.interpolation
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, heq]

/-- Over uniformly random 22 distinct query indices in `Fin 262144`, a 4-coset collision occurs
with fraction at most `693 / 262143` (`≈ 1 / 378.3`). -/
theorem coset4_pin3_fail_fraction :
    letI : DecidablePred (fun q : Fin 22 ↪ Fin (4 * 65536) => HasCoset4CollisionN q) := Classical.decPred _
    ((Finset.univ.filter (fun q : Fin 22 ↪ Fin (4 * 65536) => HasCoset4CollisionN q)).card : NNRat) /
      (Fintype.card (Fin 22 ↪ Fin (4 * 65536)) : NNRat) ≤ (693 : NNRat) / 262143 :=
  coset4_collision_fraction_le

/-! ## 5. Unified Per-Attempt Union Bound and 8-Attempt Bounds Under Named Oracle Laws -/

/-- Explicit per-attempt refusal budget decomposition:
every proved concrete term plus ONE named residual `epsResidual` (covering the unproved
high-dimensional `Q`-rank / matrix terms `epsGuard3` witness, `epsTraceQ`, `epsG4abd_off_coset4`,
`epsG4e_tail`, and oracle-to-uniform challenge transport). -/
structure PerAttemptRefusalDecomposition (pAttempt epsResidual : NNRat) : Prop where
  le_sum : pAttempt ≤ concretePerAttemptBound + epsResidual

/-- Arithmetic-only lemma (NOT a real-event refusal bound): `pAttempt` and `epsResidual` are
arbitrary rationals constrained only by `PerAttemptRefusalDecomposition` and `hResidual`.
Moreover, `concretePerAttemptBound` includes `13770396/P` (`guard3`) and `9952/P` (`trace_guard`)
whose witnesses remain open. See G34 for the real-event refusal theorem. -/
theorem perAttempt_refusal_bound_pin3 (pAttempt epsResidual : NNRat)
    (hDecomp : PerAttemptRefusalDecomposition pAttempt epsResidual)
    (hResidual : epsResidual ≤ (9 : NNRat) / 100) :
    pAttempt ≤ (1 : NNRat) / 10 := by
  calc pAttempt ≤ concretePerAttemptBound + epsResidual := hDecomp.le_sum
    _ ≤ (1 : NNRat) / 100 + (9 : NNRat) / 100 :=
        add_le_add concretePerAttemptBound_le_one_hundredth hResidual
    _ = (1 : NNRat) / 10 := by norm_num

/-- Named arithmetic relation (NOT a distribution law on real events): relates two arbitrary
rationals by `pAllEight = pAttempt ^ 8`. -/
def ProductAttemptLaw (pAllEight pAttempt : NNRat) : Prop :=
  pAllEight = pAttempt ^ 8

/-- Named arithmetic relation (NOT a distribution law on real events): relates arbitrary rationals
via a sequence `m : ℕ → NNRat`. -/
def SeqCondAttemptLaw (pAllEight pAttempt epsColl : NNRat) : Prop :=
  ∃ m : ℕ → NNRat, m 0 ≤ 1 ∧ (∀ k < 8, m (k + 1) ≤ pAttempt * m k) ∧ pAllEight ≤ m 8 + epsColl

/-- Arithmetic-only lemma (NOT a real-event refusal bound): `pAllEight`, `pAttempt`, and
`epsResidual` are arbitrary rationals not tied to any refusal event. See G34 for the real-event
8-attempt theorem over the product challenge space. -/
theorem eightAttempt_product_bound_pin3 (pAllEight pAttempt epsResidual : NNRat)
    (hLaw : ProductAttemptLaw pAllEight pAttempt)
    (hDecomp : PerAttemptRefusalDecomposition pAttempt epsResidual)
    (hResidual : epsResidual ≤ (9 : NNRat) / 100) :
    pAllEight ≤ (1 : NNRat) / 100000000 := by
  rw [hLaw, ← one_tenth_pow8]
  exact product_pow8_bound pAttempt ((1 : NNRat) / 10)
    (perAttempt_refusal_bound_pin3 pAttempt epsResidual hDecomp hResidual)

/-- Arithmetic-only lemma (NOT a real-event refusal bound): `pAllEight`, `pAttempt`, `epsResidual`,
and `epsColl` are arbitrary rationals not tied to any refusal event. -/
theorem eightAttempt_seqCond_bound_pin3 (pAllEight pAttempt epsResidual epsColl : NNRat)
    (hLaw : SeqCondAttemptLaw pAllEight pAttempt epsColl)
    (hDecomp : PerAttemptRefusalDecomposition pAttempt epsResidual)
    (hResidual : epsResidual ≤ (9 : NNRat) / 100) :
    pAllEight ≤ (1 : NNRat) / 100000000 + epsColl := by
  obtain ⟨m, h0, hstep, hsplit⟩ := hLaw
  have hp : pAttempt ≤ (1 : NNRat) / 10 :=
    perAttempt_refusal_bound_pin3 pAttempt epsResidual hDecomp hResidual
  have hstep' : ∀ k < 8, m (k + 1) ≤ ((1 : NNRat) / 10) * m k := fun k hk =>
    le_trans (hstep k hk) (mul_le_mul_of_nonneg_right hp (zero_le : 0 ≤ m k))
  rw [← one_tenth_pow8]
  exact seq_cond_pow8_bound ((1 : NNRat) / 10) epsColl pAllEight m h0 hstep' hsplit

#print axioms nonDegenerate_pin3_fail_fraction
#print axioms not_nonDegenerateValues_iff
#print axioms g4c_pin3_iff_im_ne_zero
#print axioms g4c_pin3_fail_fraction
#print axioms eqCircle_pin3_fail_fraction
#print axioms pole_pin3_fail_fraction_4096
#print axioms pole_pin3_fail_fraction_1088
#print axioms coset4_pin3_causes_g4e_f1_row_dup
#print axioms coset4_pin3_fail_fraction
#print axioms perAttempt_refusal_bound_pin3
#print axioms eightAttempt_product_bound_pin3
#print axioms eightAttempt_seqCond_bound_pin3

end AspisG33.Pin3
end
