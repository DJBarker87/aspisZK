import AspisRefusalG4bG35
import AspisRefusalTraceGenericG35
import AspisRefusalTraceCertG35

/-! # G35 Guard 2: Unconditional Closure of `traceGuard` (`112×112` over `M31`, `≤ 35 / 1000`)

Closes `PTOP.GuardModel.traceGuard (issuedOf fallback x)` unconditionally on `AttemptChallenge`
with failure fraction `≤ 35 / 1000`:
- Selects 112 rows from `elig_all = {r < 1023 | ∀ lane < 16, TraceLinkP.eligible r lane}`, all
  inactive, split as `68` columns from channels `s ∈ {2, 3}` (`23` in `s = 2`, `45` in `s = 3`)
  plus `22` columns in `s = 0` and `22` columns in `s = 1` (both with `k = 192 + j`, `j ∈ [16..37]`).
- `leftPhi112` block-upper-triangular reduction (`traceGuard_of_v0_b23_det_ne_zero`) into
  `B23` (`68×68` over `M31`) and two identical copies of `diag(lineBasis 192 u_q) * V0`
  (`22×22` over `M31`, using `lineBasis_192_nativeLineNode_ne_zero`).
- `trace_v0_real_failFrac_le`: degree `≤ 583` on `S₁²²` (`|S₁| = 262,144`), kernel-checked `22×22`
  inverse certificate `traceV0_ok`.
- `trace_b23_real_failFrac_le`: two-block degree `(≤ 8411 in S₁²², ≤ 8600 in 48 M31 challenge limbs)`
  via `blockDiagClear68` left-multiplication by `mulMat4 ((1 + t_p^2)^512)`, split `34+34` `68×68`
  inverse certificates `traceB23_ok_0..16`, and `schwartz_zippel_two_block` over `M31`.
- `real_perAttempt_refusal_bound_of_three_open_guards`: 12 guards closed (`≤ 83 / 1000`), 3 open
  (`earlySearch`, `G4d`, `G4eTailPass`). -/

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace AspisG35.Trace

open scoped BigOperators
open FieldInstance54
open PTOP.GuardModel PTOP.EndLink PTOP.EndLinkPivot PTOP.QuickObligations PTOP.Satisfier
open ManySpend.Quick
open AspisG33.Generic AspisG33.Pin3
open AspisG34.Generic AspisG34.RankGeneric AspisG34.Pin3 AspisG34.G4a
open AspisG35.QRingGeneric AspisG35.Raw112 AspisG35.G4b AspisG35.TraceGeneric AspisG35.TraceCert

/-! ## 0. Pure-`decide` row-selection and metadata checks (before `Classical.propDecidable`) -/

private theorem traceB23Row_lt_1023 :
    allRangeAuxG 8 0 68 (fun j => decide (traceB23Row j < 1023)) = true := by decide

private theorem traceS0Row_lt_1023 :
    allRangeAuxG 8 0 22 (fun j => decide (traceS0Row.getD j 0 < 1023)) = true := by decide

private theorem traceS1Row_lt_1023 :
    allRangeAuxG 8 0 22 (fun j => decide (traceS1Row.getD j 0 < 1023)) = true := by decide

private theorem traceB23_meta_ok :
    allRangeAuxG 8 0 68 (fun j =>
      let k := traceB23K j
      let r := traceB23Row j
      let s := traceB23S j
      decide (4 * k + s < 1024 ∧ tau (4 * k + s) = r ∧ (s = 2 ∨ s = 3) ∧
        (s = 2 → j < 23) ∧ (s = 3 → 23 ≤ j) ∧ k ≤ 255)) = true := by decide

private theorem traceS01_meta_ok :
    allRangeAuxG 8 0 22 (fun j =>
      let dj := traceV0J.getD j 0
      let r0 := traceS0Row.getD j 0
      let r1 := traceS1Row.getD j 0
      decide (dj < 64 ∧ 4 * (192 + dj) < 1024 ∧
        tau (4 * (192 + dj)) = r0 ∧ tau (4 * (192 + dj) + 1) = r1)) = true := by decide

private def eligibleBool (r l : ℕ) : Bool :=
  decide (r < 1024 ∧ l < 16) &&
  !decide ((r = 1014 ∧ 3 ≤ l ∧ l < 13) ∨ (r = 1015 ∧ 2 ≤ l ∧ l < 16) ∨
     (r = 1018 ∧ 10 ≤ l ∧ l < 16)) &&
  (if r < 912 then decide (13 ≤ r % 16)
   else if r < 1008 then decide (r % 4 = 0 ∨ r % 4 = 3 ∨ (r % 4 = 1 ∧ 8 < l))
   else
     let t := r - 1008
     !decide (((t < 6 ∨ t = 8 ∨ t = 12 ∨ t = 14) ∧ l ≤ 10) ∨
        (t = 6 ∧ l < 3) ∨ (t = 7 ∧ l < 2) ∨ (t = 9 ∧ l ≤ 10) ∨ (t = 10 ∧ l < 10)))

private theorem eligibleBool_imp (r l : ℕ) (h : eligibleBool r l = true) :
    PTOP.TraceLinkP.eligible r l := by
  unfold eligibleBool at h
  unfold PTOP.TraceLinkP.eligible
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, ?_⟩
  have h2 := h.2
  split_ifs at h2 ⊢
  · exact decide_eq_true_eq.mp h2
  · exact decide_eq_true_eq.mp h2
  · rw [Bool.not_eq_true', decide_eq_false_iff_not] at h2; exact h2

private theorem traceB23_elig_inactive :
    allRangeAuxG 8 0 68 (fun j =>
      let r : Fin 1024 := ⟨traceB23Row j % 1024, Nat.mod_lt _ (by decide)⟩
      decide (¬ R0P.CopyActiveRow r) &&
        allRangeAuxG 5 0 16 (fun l => eligibleBool r.val l)) = true := by decide

private theorem traceS01_elig_inactive :
    allRangeAuxG 8 0 22 (fun j =>
      let r0 : Fin 1024 := ⟨traceS0Row.getD j 0 % 1024, Nat.mod_lt _ (by decide)⟩
      let r1 : Fin 1024 := ⟨traceS1Row.getD j 0 % 1024, Nat.mod_lt _ (by decide)⟩
      decide (¬ R0P.CopyActiveRow r0 ∧ ¬ R0P.CopyActiveRow r1) &&
        allRangeAuxG 5 0 16 (fun l =>
          eligibleBool r0.val l && eligibleBool r1.val l)) = true := by decide

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local irreducible] PTOP.R2L.Compile.unissuedPublic PTOP.R2L.CompileB.sourceTerminal

/-! ## 0b. Small local polynomial-degree & two-block evaluation helpers -/

private noncomputable def evalTwoHomT (v : Fin 22 → M31) (y : Fin 48 → M31) :
    MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31) →+* M31 :=
  (MvPolynomial.eval v).comp (MvPolynomial.map (MvPolynomial.eval y))

private theorem evalTwoHomT_apply (v : Fin 22 → M31) (y : Fin 48 → M31)
    (p : MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)) :
    evalTwoHomT v y p = evalTwo v y p := rfl

private theorem evalTwoT_C (v : Fin 22 → M31) (y : Fin 48 → M31) (c : MvPolynomial (Fin 48) M31) :
    evalTwo v y (MvPolynomial.C c) = MvPolynomial.eval y c := by
  unfold evalTwo; simp [MvPolynomial.map_C, MvPolynomial.eval_C]

private theorem linePolyMv_totalDegree_le_t {R : Type*} [CommRing R] {σ : Type*}
    (n : ℕ) (p : MvPolynomial σ R) :
    (linePolyMv n p).totalDegree ≤ n * p.totalDegree := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    rw [linePolyMv]
    by_cases hn : n = 0
    · rw [dite_eq_left hn]; simp
    · rw [dite_eq_right hn]
      have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      have hpp : (2 * p * p - 1).totalDegree ≤ 2 * p.totalDegree := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
        have h2 : (2 : MvPolynomial σ R).totalDegree ≤ 0 := by
          have : (2 : MvPolynomial σ R) = MvPolynomial.C 2 := (map_ofNat MvPolynomial.C 2).symm
          rw [this, MvPolynomial.totalDegree_C]
        have h2p : (2 * p).totalDegree ≤ p.totalDegree :=
          (MvPolynomial.totalDegree_mul _ _).trans (by omega)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      have hih := (ih (n / 2) hlt (2 * p * p - 1)).trans (Nat.mul_le_mul_left _ hpp)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      by_cases hm : n % 2 = 0
      · rw [ite_eq_left hm, MvPolynomial.totalDegree_one, zero_add]
        have hmul : n / 2 * (2 * p.totalDegree) = (2 * (n / 2)) * p.totalDegree := by ring
        rw [hmul] at hih
        exact hih.trans (Nat.mul_le_mul_right _ (by omega))
      · rw [ite_eq_right hm]
        have hmul : n / 2 * (2 * p.totalDegree) = (2 * (n / 2)) * p.totalDegree := by ring
        rw [hmul] at hih
        have hadd : p.totalDegree + (2 * (n / 2)) * p.totalDegree = (1 + 2 * (n / 2)) * p.totalDegree := by ring
        have hle : p.totalDegree + (linePolyMv (n / 2) (2 * p * p - 1)).totalDegree ≤
            (1 + 2 * (n / 2)) * p.totalDegree := by linarith
        exact hle.trans (Nat.mul_le_mul_right _ (by omega))

private theorem det_totalDegree_le_cols_t {R : Type*} [CommRing R] {σ : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ R)) (d : Fin n → ℕ)
    (hcol : ∀ i j : Fin n, (M i j).totalDegree ≤ d j) :
    M.det.totalDegree ≤ ∑ j : Fin n, d j := by
  rw [Matrix.det_apply]
  have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ R) (D : ℕ),
      (∀ x ∈ s, (f x).totalDegree ≤ D) → (∑ x ∈ s, f x).totalDegree ≤ D := by
    intro ι s f D hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hf a (Finset.mem_insert_self _ _)) (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))
  have hprod : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ R) (dg : ι → ℕ),
      (∀ x ∈ s, (f x).totalDegree ≤ dg x) → (∏ x ∈ s, f x).totalDegree ≤ ∑ x ∈ s, dg x := by
    intro ι s f dg hf
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (Nat.add_le_add (hf a (Finset.mem_insert_self _ _)) (ih fun x hx => hf x (Finset.mem_insert_of_mem hx)))
  refine hsum Finset.univ _ _ fun π _ => ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  exact hprod Finset.univ _ d fun j _ => hcol (π j) j

private theorem qdeg_limb_le_t (p : ChalQPoly) (l : Fin 4) : (p.limb l).totalDegree ≤ qdeg p := by
  have h := (qdeg_le_iff p (qdeg p)).mp le_rfl
  fin_cases l
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

private theorem coeffDeg_zero_t {R : Type*} [CommRing R] {σ₁ σ₂ : Type*} :
    coeffDeg (0 : MvPolynomial σ₁ (MvPolynomial σ₂ R)) = 0 := by
  unfold coeffDeg; simp

private theorem coeffDeg_one_t {R : Type*} [CommRing R] {σ₁ σ₂ : Type*} :
    coeffDeg (1 : MvPolynomial σ₁ (MvPolynomial σ₂ R)) ≤ 0 := by
  have h1 : (1 : MvPolynomial σ₁ (MvPolynomial σ₂ R)) = MvPolynomial.C 1 := (map_one MvPolynomial.C).symm
  rw [h1]
  exact (coeffDeg_C 1).trans (by simp)

private theorem coeffDeg_X_t {R : Type*} [CommRing R] {σ₁ σ₂ : Type*} (i : σ₁) :
    coeffDeg (MvPolynomial.X i : MvPolynomial σ₁ (MvPolynomial σ₂ R)) ≤ 0 := by
  unfold coeffDeg
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.coeff_X]
  split_ifs <;> simp

/-! ## 1. `lineBasis` factorization at `192` and nonvanishing on `nativeLineNode` -/

private theorem lineBasis_add_mul_pow2 {K : Type*} [Field K] :
    ∀ (k a b : ℕ) (hb : b < 2 ^ k) (u : K),
      PTOP.ProtocolRecords.lineBasis (a * 2 ^ k + b) u =
        PTOP.ProtocolRecords.lineBasis (a * 2 ^ k) u * PTOP.ProtocolRecords.lineBasis b u
  | 0, a, b, hb, u => by
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0
    conv_rhs => arg 2; rw [PTOP.ProtocolRecords.lineBasis]
    simp
  | k + 1, a, b, hb, u => by
    by_cases ha : a = 0
    · subst ha
      conv_rhs => rw [zero_mul, PTOP.ProtocolRecords.lineBasis]
      simp
    · have hne : a * 2 ^ (k + 1) + b ≠ 0 := by
        have hpos : 0 < 2 ^ (k + 1) := pow_pos (by decide) (k + 1)
        have h1 : 1 ≤ a := Nat.pos_of_ne_zero ha
        have h2 : 1 * 2 ^ (k + 1) ≤ a * 2 ^ (k + 1) := Nat.mul_le_mul_right _ h1
        omega
      have ha_ne : a * 2 ^ (k + 1) ≠ 0 := by
        have hpos : 0 < 2 ^ (k + 1) := pow_pos (by decide) (k + 1)
        exact Nat.mul_ne_zero ha (Nat.ne_of_gt hpos)
      have hdiv1 : (a * 2 ^ (k + 1) + b) / 2 = a * 2 ^ k + b / 2 := by
        rw [pow_succ, ← mul_assoc, mul_comm (a * 2 ^ k) 2, Nat.mul_add_div (by decide)]
      have hmod1 : (a * 2 ^ (k + 1) + b) % 2 = b % 2 := by
        rw [pow_succ, ← mul_assoc, mul_comm (a * 2 ^ k) 2, Nat.mul_add_mod]
      have hdiv2 : (a * 2 ^ (k + 1)) / 2 = a * 2 ^ k := by
        rw [pow_succ, ← mul_assoc, Nat.mul_div_cancel _ (by decide)]
      have hmod2 : (a * 2 ^ (k + 1)) % 2 = 0 := by
        rw [pow_succ, ← mul_assoc, Nat.mul_mod_left]
      have hb2 : b / 2 < 2 ^ k := by
        rw [pow_succ] at hb; omega
      conv_lhs => rw [PTOP.ProtocolRecords.lineBasis]
      rw [ite_eq_right hne, hdiv1, hmod1, lineBasis_add_mul_pow2 k a (b / 2) hb2]
      conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
      rw [ite_eq_right ha_ne, hdiv2, hmod2, ite_eq_left rfl, one_mul]
      by_cases hb0 : b = 0
      · subst hb0
        conv_rhs => arg 2; rw [PTOP.ProtocolRecords.lineBasis]
        simp only [↓reduceIte, Nat.zero_mod, Nat.zero_div, one_mul, mul_one]
        conv_lhs => arg 2; rw [PTOP.ProtocolRecords.lineBasis]
        simp
      · conv_rhs => arg 2; rw [PTOP.ProtocolRecords.lineBasis]
        rw [ite_eq_right hb0]
        ring

theorem lineBasis_192_add {K : Type*} [Field K] (j : ℕ) (hj : j < 64) (u : K) :
    PTOP.ProtocolRecords.lineBasis (192 + j) u =
      PTOP.ProtocolRecords.lineBasis 192 u * PTOP.ProtocolRecords.lineBasis j u := by
  simpa using lineBasis_add_mul_pow2 6 3 j (by omega) u

private theorem lineBasis_double {K : Type*} [Field K] (m : ℕ) (hm : m ≠ 0) (u : K) :
    PTOP.ProtocolRecords.lineBasis (2 * m) u =
      PTOP.ProtocolRecords.lineBasis m (2 * u * u - 1) := by
  conv_lhs => rw [PTOP.ProtocolRecords.lineBasis]
  have h2m : 2 * m ≠ 0 := by omega
  rw [ite_eq_right h2m, Nat.mul_mod_right, ite_eq_left rfl, one_mul,
      Nat.mul_div_cancel_left _ (by decide)]

private theorem lineBasis_192_formula {K : Type*} [Field K] (u : K) :
    let f : K → K := fun x => 2 * x * x - 1
    let u6 := f (f (f (f (f (f u)))))
    PTOP.ProtocolRecords.lineBasis 192 u = u6 * f u6 := by
  dsimp only
  rw [show (192 : ℕ) = 2 * 96 by rfl, lineBasis_double 96 (by decide),
      show (96 : ℕ) = 2 * 48 by rfl, lineBasis_double 48 (by decide),
      show (48 : ℕ) = 2 * 24 by rfl, lineBasis_double 24 (by decide),
      show (24 : ℕ) = 2 * 12 by rfl, lineBasis_double 12 (by decide),
      show (12 : ℕ) = 2 * 6 by rfl, lineBasis_double 6 (by decide),
      show (6 : ℕ) = 2 * 3 by rfl, lineBasis_double 3 (by decide)]
  set x := 2 * (2 * (2 * (2 * (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) *
    (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) - 1) *
    (2 * (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) *
    (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) - 1) - 1) *
    (2 * (2 * (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) *
    (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) - 1) *
    (2 * (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) *
    (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) - 1) - 1) - 1) *
    (2 * (2 * (2 * (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) *
    (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) - 1) *
    (2 * (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) *
    (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) - 1) - 1) *
    (2 * (2 * (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) *
    (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) - 1) *
    (2 * (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) *
    (2 * (2 * u * u - 1) * (2 * u * u - 1) - 1) - 1) - 1) - 1) - 1
  conv_lhs => rw [PTOP.ProtocolRecords.lineBasis]
  simp only [show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) % 2 ≠ 0 by decide,
    show (3 : ℕ) / 2 = 1 by rfl, ↓reduceIte]
  conv_lhs => arg 2; rw [PTOP.ProtocolRecords.lineBasis]
  simp only [show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) % 2 ≠ 0 by decide,
    show (1 : ℕ) / 2 = 0 by rfl, ↓reduceIte]
  conv_lhs => arg 2; arg 2; rw [PTOP.ProtocolRecords.lineBasis]
  simp

private theorem circleGen_pow_sq_re (m : ℕ) :
    2 * (circleGen ^ m).re * (circleGen ^ m).re - 1 = (circleGen ^ (2 * m)).re := by
  have hn := circleGen_pow_norm m
  have h1 := sq_re_of_norm (circleGen ^ m) hn
  rw [← h1, ← pow_add, show m + m = 2 * m by ring]

private theorem circleGen_pow_re_ne_zero_of_not_dvd (M : ℕ) (hndvd : ¬ (2 ^ 29 ∣ M)) :
    (circleGen ^ M).re ≠ 0 := by
  intro hre
  have hnorm := circleGen_pow_norm M
  rw [hre, zero_mul, zero_add] at hnorm
  have hsq : (circleGen ^ M) * (circleGen ^ M) = -1 := by
    apply QuadraticAlgebra.ext
    · change ((circleGen ^ M) * (circleGen ^ M)).re = (-1 : M31)
      rw [cm31_re_mul, hre, zero_mul, zero_sub, hnorm]
    · change ((circleGen ^ M) * (circleGen ^ M)).im = (0 : M31)
      rw [cm31_im_mul, hre]; ring
  have hpow4 : circleGen ^ (4 * M) = 1 := by
    have h4 : 4 * M = (M + M) + (M + M) := by ring
    rw [h4, pow_add, pow_add, hsq]
    ring
  have hndvd4 : ¬ (2 ^ 31 ∣ 4 * M) := by
    intro h4
    rcases h4 with ⟨q, hq⟩
    apply hndvd
    refine ⟨q, ?_⟩
    have hpow : (2 : ℕ) ^ 31 = 4 * 2 ^ 29 := by norm_num
    omega
  exact circleGen_pow_ne_one_of_not_dvd hndvd4 hpow4

theorem lineBasis_192_nativeLineNode_ne_zero (n : ℕ) :
    PTOP.ProtocolRecords.lineBasis 192 (nativeLineNode n) ≠ 0 := by
  rw [lineBasis_192_formula, nativeLineNode_eq_circleGen_re]
  set m := 2048 + 8192 * Native.rev18 n
  simp only [circleGen_pow_sq_re]
  have h1 : 2 * (2 * (2 * (2 * (2 * (2 * m))))) = 64 * m := by ring
  have h2 : 2 * (64 * m) = 128 * m := by ring
  rw [h1, h2]
  apply mul_ne_zero
  · apply circleGen_pow_re_ne_zero_of_not_dvd
    intro ⟨q, hq⟩
    have : 64 * (2048 + 8192 * Native.rev18 n) = 2 ^ 17 * (1 + 4 * Native.rev18 n) := by ring
    have hpow : (2 : ℕ) ^ 29 = 2 ^ 17 * 4096 := by norm_num
    omega
  · apply circleGen_pow_re_ne_zero_of_not_dvd
    intro ⟨q, hq⟩
    have : 128 * (2048 + 8192 * Native.rev18 n) = 2 ^ 18 * (1 + 4 * Native.rev18 n) := by ring
    have hpow : (2 : ℕ) ^ 29 = 2 ^ 18 * 2048 := by norm_num
    omega

/-! ## 2. Block equivalences, row selection, and `leftPhi112` reduction for `traceGuard` -/

def eR112T : _root_.Equiv (Fin 68 ⊕ Fin 2 × Fin 22) (Fin 112) where
  toFun
    | Sum.inl i =>
      if h1 : i.val < 24 then ⟨i.val, by omega⟩
      else if h2 : i.val < 46 then ⟨24 + 4 * (i.val - 24) + 2, by omega⟩
      else ⟨24 + 4 * (i.val - 46) + 3, by omega⟩
    | Sum.inr (s, q) => ⟨24 + 4 * q.val + s.val, by omega⟩
  invFun k :=
    if h : k.val < 24 then Sum.inl ⟨k.val, by omega⟩
    else if h2 : (k.val - 24) % 4 = 2 then Sum.inl ⟨24 + (k.val - 24) / 4, by omega⟩
    else if h3 : (k.val - 24) % 4 = 3 then Sum.inl ⟨46 + (k.val - 24) / 4, by omega⟩
    else Sum.inr (⟨(k.val - 24) % 4, by omega⟩, ⟨(k.val - 24) / 4, by omega⟩)
  left_inv x := by
    rcases x with i | ⟨s, q⟩
    · by_cases h1 : i.val < 24
      · simp [h1]
      · by_cases h2 : i.val < 46
        · simp only [h1, h2, ↓reduceDIte,
            show ¬ (24 + 4 * (i.val - 24) + 2 < 24) by omega,
            show (24 + 4 * (i.val - 24) + 2 - 24) % 4 = 2 by omega]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · simp only [h1, h2, ↓reduceDIte,
            show ¬ (24 + 4 * (i.val - 46) + 3 < 24) by omega,
            show ¬ ((24 + 4 * (i.val - 46) + 3 - 24) % 4 = 2) by omega,
            show (24 + 4 * (i.val - 46) + 3 - 24) % 4 = 3 by omega]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · have hs : s.val < 2 := s.isLt
      simp only [show ¬ (24 + 4 * q.val + s.val < 24) by omega, ↓reduceDIte]
      have hmod : (24 + 4 * q.val + s.val - 24) % 4 = s.val := by omega
      have hdiv : (24 + 4 * q.val + s.val - 24) / 4 = q.val := by omega
      simp only [hmod, hdiv, show s.val ≠ 2 by omega, show s.val ≠ 3 by omega, ↓reduceDIte]
  right_inv k := by
    by_cases h : k.val < 24
    · simp [h]
    · by_cases h2 : (k.val - 24) % 4 = 2
      · simp only [h, h2, ↓reduceDIte]
        rw [dite_eq_right (show ¬ (24 + (k.val - 24) / 4 < 24) by omega),
            dite_eq_left (show 24 + (k.val - 24) / 4 < 46 by omega)]
        exact Fin.ext (by dsimp; omega)
      · by_cases h3 : (k.val - 24) % 4 = 3
        · simp only [h, h2, h3, show (3 : ℕ) ≠ 2 by decide, ↓reduceDIte]
          rw [dite_eq_right (show ¬ (46 + (k.val - 24) / 4 < 24) by omega),
              dite_eq_right (show ¬ (46 + (k.val - 24) / 4 < 46) by omega)]
          exact Fin.ext (by dsimp; omega)
        · simp only [h, h2, h3, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)

def traceColRow : Fin 68 ⊕ Fin 2 × Fin 22 → Fin 1024
  | Sum.inl j =>
    ⟨traceB23Row j.val, by
      have h := allRangeAuxG_mem 8 0 68 _ (by decide) traceB23Row_lt_1023 j.val (Nat.zero_le _) j.isLt
      rw [decide_eq_true_eq] at h; omega⟩
  | Sum.inr (s, j) =>
    if s.val = 0 then
      ⟨traceS0Row.getD j.val 0, by
        have h := allRangeAuxG_mem 8 0 22 _ (by decide) traceS0Row_lt_1023 j.val (Nat.zero_le _) j.isLt
        rw [decide_eq_true_eq] at h; omega⟩
    else
      ⟨traceS1Row.getD j.val 0, by
        have h := allRangeAuxG_mem 8 0 22 _ (by decide) traceS1Row_lt_1023 j.val (Nat.zero_le _) j.isLt
        rw [decide_eq_true_eq] at h; omega⟩

private theorem traceColRow_mem_eligible (lane : Fin 16) (x : Fin 68 ⊕ Fin 2 × Fin 22) :
    traceColRow x ∈ eligibleRows lane := by
  unfold eligibleRows privateRows
  rw [List.mem_filter, List.mem_filter]
  refine ⟨⟨List.mem_finRange _, ?_⟩, ?_⟩
  · rcases x with j | ⟨s, j⟩
    · exact allRangeAuxG_mem 8 0 68 _ (by decide) traceB23Row_lt_1023 j.val (Nat.zero_le _) j.isLt
    · fin_cases s
      · exact allRangeAuxG_mem 8 0 22 _ (by decide) traceS0Row_lt_1023 j.val (Nat.zero_le _) j.isLt
      · exact allRangeAuxG_mem 8 0 22 _ (by decide) traceS1Row_lt_1023 j.val (Nat.zero_le _) j.isLt
  · rcases x with j | ⟨s, j⟩
    · have hlt := allRangeAuxG_mem 8 0 68 _ (by decide) traceB23Row_lt_1023 j.val (Nat.zero_le _) j.isLt
      rw [decide_eq_true_eq] at hlt
      have h := allRangeAuxG_mem 8 0 68 _ (by decide) traceB23_elig_inactive j.val (Nat.zero_le _) j.isLt
      simp only [Bool.and_eq_true] at h
      have hl := eligibleBool_imp _ _ (allRangeAuxG_mem 5 0 16 _ (by decide) h.2 lane.val (Nat.zero_le _) lane.isLt)
      have hmod : traceB23Row j.val % 1024 = traceB23Row j.val := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hl
      exact decide_eq_true_eq.mpr hl
    · fin_cases s
      · have hlt := allRangeAuxG_mem 8 0 22 _ (by decide) traceS0Row_lt_1023 j.val (Nat.zero_le _) j.isLt
        rw [decide_eq_true_eq] at hlt
        have h := allRangeAuxG_mem 8 0 22 _ (by decide) traceS01_elig_inactive j.val (Nat.zero_le _) j.isLt
        simp only [Bool.and_eq_true] at h
        have hl := allRangeAuxG_mem 5 0 16 _ (by decide) h.2 lane.val (Nat.zero_le _) lane.isLt
        simp only [Bool.and_eq_true] at hl
        have hmod : traceS0Row.getD j.val 0 % 1024 = traceS0Row.getD j.val 0 := Nat.mod_eq_of_lt (by omega)
        have he := eligibleBool_imp _ _ hl.1
        rw [hmod] at he
        exact decide_eq_true_eq.mpr he
      · have hlt := allRangeAuxG_mem 8 0 22 _ (by decide) traceS1Row_lt_1023 j.val (Nat.zero_le _) j.isLt
        rw [decide_eq_true_eq] at hlt
        have h := allRangeAuxG_mem 8 0 22 _ (by decide) traceS01_elig_inactive j.val (Nat.zero_le _) j.isLt
        simp only [Bool.and_eq_true] at h
        have hl := allRangeAuxG_mem 5 0 16 _ (by decide) h.2 lane.val (Nat.zero_le _) lane.isLt
        simp only [Bool.and_eq_true] at hl
        have hmod : traceS1Row.getD j.val 0 % 1024 = traceS1Row.getD j.val 0 := Nat.mod_eq_of_lt (by omega)
        have he := eligibleBool_imp _ _ hl.2
        rw [hmod] at he
        exact decide_eq_true_eq.mpr he

private theorem traceColRow_inactive (fallback : QM31 × QM31) (x : AttemptChallenge)
    (col : Fin 68 ⊕ Fin 2 × Fin 22) :
    inactive (issuedOf fallback x) (traceColRow col) := by
  rw [issuedOf_inactive_iff, R0P.copyInactiveRows, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases col with j | ⟨s, j⟩
  · have hlt := allRangeAuxG_mem 8 0 68 _ (by decide) traceB23Row_lt_1023 j.val (Nat.zero_le _) j.isLt
    rw [decide_eq_true_eq] at hlt
    have h := allRangeAuxG_mem 8 0 68 _ (by decide) traceB23_elig_inactive j.val (Nat.zero_le _) j.isLt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hmod : traceB23Row j.val % 1024 = traceB23Row j.val := Nat.mod_eq_of_lt (by omega)
    have heq : (⟨traceB23Row j.val % 1024, Nat.mod_lt _ (by decide)⟩ : Fin 1024) = traceColRow (Sum.inl j) :=
      Fin.ext (by dsimp [traceColRow]; exact hmod)
    exact heq ▸ h.1
  · fin_cases s
    · have hlt := allRangeAuxG_mem 8 0 22 _ (by decide) traceS0Row_lt_1023 j.val (Nat.zero_le _) j.isLt
      rw [decide_eq_true_eq] at hlt
      have h := allRangeAuxG_mem 8 0 22 _ (by decide) traceS01_elig_inactive j.val (Nat.zero_le _) j.isLt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hmod : traceS0Row.getD j.val 0 % 1024 = traceS0Row.getD j.val 0 := Nat.mod_eq_of_lt (by omega)
      have heq : (⟨traceS0Row.getD j.val 0 % 1024, Nat.mod_lt _ (by decide)⟩ : Fin 1024) =
          traceColRow (Sum.inr (0, j)) :=
        Fin.ext (by dsimp [traceColRow]; exact hmod)
      exact heq ▸ h.1.1
    · have hlt := allRangeAuxG_mem 8 0 22 _ (by decide) traceS1Row_lt_1023 j.val (Nat.zero_le _) j.isLt
      rw [decide_eq_true_eq] at hlt
      have h := allRangeAuxG_mem 8 0 22 _ (by decide) traceS01_elig_inactive j.val (Nat.zero_le _) j.isLt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have hmod : traceS1Row.getD j.val 0 % 1024 = traceS1Row.getD j.val 0 := Nat.mod_eq_of_lt (by omega)
      have heq : (⟨traceS1Row.getD j.val 0 % 1024, Nat.mod_lt _ (by decide)⟩ : Fin 1024) =
          traceColRow (Sum.inr (1, j)) :=
        Fin.ext (by dsimp [traceColRow]; exact hmod)
      exact heq ▸ h.1.2

def traceV0Mat (u : Fin 22 → M31) : Matrix (Fin 22) (Fin 22) M31 :=
  Matrix.of fun q j => PTOP.ProtocolRecords.lineBasis (traceV0J.getD j.val 0) (u q)

noncomputable def traceB23Mat (fallback : QM31 × QM31) (x : AttemptChallenge) : Matrix (Fin 68) (Fin 68) M31 :=
  Matrix.of fun i j =>
    let r := traceColRow (Sum.inl j)
    let k := traceB23K j.val
    let s := traceB23S j.val
    if h1 : i.val < 24 then
      let kind : Fin 7 := ⟨1 + i.val / 4, by omega⟩
      let l : Fin 4 := ⟨i.val % 4, by omega⟩
      limb (rawWeight (issuedOf fallback x) kind r - rawWeight (issuedOf fallback x) kind 1023) l
    else if h2 : i.val < 46 then
      let q : Fin 22 := ⟨i.val - 24, by omega⟩
      if s = 2 then PTOP.ProtocolRecords.lineBasis k (nativeLineNode (x.queries q).val) else 0
    else
      let q : Fin 22 := ⟨i.val - 46, by omega⟩
      (if s = 3 then PTOP.ProtocolRecords.lineBasis k (nativeLineNode (x.queries q).val) else 0) -
        PTOP.ProtocolRecords.lineBasis 255 (nativeLineNode (x.queries q).val)

private theorem tau_1023 : tau 1023 = (1023 : Fin 1024).val := by decide

theorem traceGuard_of_v0_b23_det_ne_zero (fallback : QM31 × QM31) (x : AttemptChallenge)
    (hv0 : (traceV0Mat (fun q => nativeLineNode (x.queries q).val)).det ≠ 0)
    (hb23 : (traceB23Mat fallback x).det ≠ 0) :
    PTOP.GuardModel.traceGuard (issuedOf fallback x) := by
  set c := issuedOf fallback x
  -- Build the 112×112 matrix with columns `balancedRaw c 1023 (traceColRow col)`
  let A : Matrix (Fin 112) (Fin 68 ⊕ Fin 2 × Fin 22) M31 :=
    Matrix.of fun k col => balancedRaw c 1023 (traceColRow col) k
  let cxM : Fin 22 → M31 := fun q => (Native.circlePower (x.queries q).val).re
  let cyM : Fin 22 → M31 := fun q => (Native.circlePower (x.queries q).val).im
  let P := leftPhi112 cxM cyM
  let PA : Matrix (Fin 112) (Fin 68 ⊕ Fin 2 × Fin 22) M31 := P * A
  let M : Matrix (Fin 68 ⊕ Fin 2 × Fin 22) (Fin 68 ⊕ Fin 2 × Fin 22) M31 :=
    Matrix.of fun r col => PA (eR112T r) col
  have hPA_lt24 : ∀ (i : Fin 112) (col : Fin 68 ⊕ Fin 2 × Fin 22), i.val < 24 →
      PA i col = A i col := by
    intro i col hi
    change (P * A) i col = A i col
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [P, leftPhi112, hi]
    · intro k _ hki
      have : P i k = 0 := by simp [P, leftPhi112, hi, hki.symm]
      rw [this, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hPA_query : ∀ (q : Fin 22) (s : Fin 4) (col : Fin 68 ⊕ Fin 2 × Fin 22)
      (k : ℕ) (s0 : Fin 4) (hk : 4 * k + s0.val < 1024)
      (htau : tau (4 * k + s0.val) = (traceColRow col).val),
      PA ⟨24 + 4 * q.val + s.val, by omega⟩ col =
        (if s0 = s then PTOP.ProtocolRecords.lineBasis k (nativeLineNode (x.queries q).val) else 0) -
        (if s = ⟨3, by omega⟩ then PTOP.ProtocolRecords.lineBasis 255 (nativeLineNode (x.queries q).val) else 0) := by
    intro q s col k s0 hk htau
    let B : Matrix (Fin 112) (Fin 112) M31 := Matrix.of fun i _ => A i col
    have hPA_eq : PA ⟨24 + 4 * q.val + s.val, by omega⟩ col =
        (P * B) ⟨24 + 4 * q.val + s.val, by omega⟩ 0 := by
      change (P * A) _ col = (P * B) _ 0
      simp only [Matrix.mul_apply, B, Matrix.of_apply]
    rw [hPA_eq, leftPhi112_mul_query]
    have hvec : (fun t : Fin 4 => B ⟨24 + 4 * q.val + t.val, by omega⟩ 0) =
        (fun t : Fin 4 => raw c (traceColRow col) ⟨24 + 4 * q.val + t.val, by omega⟩) -
        (fun t : Fin 4 => raw c 1023 ⟨24 + 4 * q.val + t.val, by omega⟩) := by
      funext t
      have hia : inactive c (traceColRow col) := traceColRow_inactive fallback x col
      simp only [B, A, Matrix.of_apply, balancedRaw, hia, ↓reduceIte, Pi.sub_apply]
    rw [hvec]
    have hphi_sub : ∀ v₁ v₂ : Fin 4 → M31,
        PTOP.ProtocolRecords.phi (cxM q) (cyM q) (v₁ - v₂) s =
          PTOP.ProtocolRecords.phi (cxM q) (cyM q) v₁ s -
          PTOP.ProtocolRecords.phi (cxM q) (cyM q) v₂ s := by
      intro v₁ v₂
      rw [← phiMatrixM31_mulVec, ← phiMatrixM31_mulVec, ← phiMatrixM31_mulVec,
          Matrix.mulVec_sub, Pi.sub_apply]
    rw [hphi_sub]
    have h1 := phi112_raw_query_entry fallback x q s (traceColRow col) k s0 hk htau
    have h2 := phi112_raw_query_entry fallback x q s 1023 255 ⟨3, by omega⟩ (by omega) tau_1023
    rw [h1, h2]
    have hcomm : (⟨3, by omega⟩ = s) ↔ (s = ⟨3, by omega⟩) := eq_comm
    simp only [hcomm]
  have hM_bl : ∀ (s : Fin 2) (q : Fin 22) (j : Fin 68),
      M (Sum.inr (s, q)) (Sum.inl j) = 0 := by
    intro s q j
    have hm := allRangeAuxG_mem 8 0 68 _ (by decide) traceB23_meta_ok j.val (Nat.zero_le _) j.isLt
    simp only [decide_eq_true_eq] at hm
    have hs0_lt : traceB23S j.val < 4 := by rcases hm.2.2.1 with h | h <;> omega
    have hs_lt : s.val < 4 := by omega
    have hq := hPA_query q ⟨s.val, hs_lt⟩ (Sum.inl j) (traceB23K j.val) ⟨traceB23S j.val, hs0_lt⟩
      hm.1 hm.2.1
    change PA ⟨24 + 4 * q.val + s.val, by omega⟩ (Sum.inl j) = 0
    rw [hq]
    have hne1 : (⟨traceB23S j.val, hs0_lt⟩ : Fin 4) ≠ ⟨s.val, hs_lt⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; rcases hm.2.2.1 with h | h <;> omega
    have hne2 : (⟨s.val, hs_lt⟩ : Fin 4) ≠ ⟨3, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    rw [ite_eq_right hne1, ite_eq_right hne2, sub_zero]
  have hM_bo : ∀ (s t : Fin 2) (q j : Fin 22), s ≠ t →
      M (Sum.inr (s, q)) (Sum.inr (t, j)) = 0 := by
    intro s t q j hst
    have hm := allRangeAuxG_mem 8 0 22 _ (by decide) traceS01_meta_ok j.val (Nat.zero_le _) j.isLt
    simp only [decide_eq_true_eq] at hm
    have hs_lt : s.val < 4 := by omega
    have ht_lt : t.val < 4 := by omega
    have htau : tau (4 * (192 + traceV0J.getD j.val 0) + t.val) = (traceColRow (Sum.inr (t, j))).val := by
      fin_cases t
      · simpa [traceColRow] using hm.2.2.1
      · simpa [traceColRow] using hm.2.2.2
    have hk : 4 * (192 + traceV0J.getD j.val 0) + t.val < 1024 := by omega
    have hq := hPA_query q ⟨s.val, hs_lt⟩ (Sum.inr (t, j)) (192 + traceV0J.getD j.val 0) ⟨t.val, ht_lt⟩ hk htau
    change PA ⟨24 + 4 * q.val + s.val, by omega⟩ (Sum.inr (t, j)) = 0
    rw [hq]
    have hne1 : (⟨t.val, ht_lt⟩ : Fin 4) ≠ ⟨s.val, hs_lt⟩ := by
      intro heq; exact hst (Fin.ext (congrArg Fin.val heq).symm)
    have hne2 : (⟨s.val, hs_lt⟩ : Fin 4) ≠ ⟨3, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    rw [ite_eq_right hne1, ite_eq_right hne2, sub_zero]
  have hM_b23 : (Matrix.of fun i j : Fin 68 => M (Sum.inl i) (Sum.inl j)) = traceB23Mat fallback x := by
    ext i j
    simp only [Matrix.of_apply, M, traceB23Mat]
    have hm := allRangeAuxG_mem 8 0 68 _ (by decide) traceB23_meta_ok j.val (Nat.zero_le _) j.isLt
    simp only [decide_eq_true_eq] at hm
    have hs0_lt : traceB23S j.val < 4 := by rcases hm.2.2.1 with h | h <;> omega
    by_cases h1 : i.val < 24
    · simp only [eR112T, Equiv.coe_fn_mk, dite_eq_left h1]
      rw [hPA_lt24 _ _ h1]
      have hia : inactive c (traceColRow (Sum.inl j)) := traceColRow_inactive fallback x (Sum.inl j)
      simp only [A, Matrix.of_apply, balancedRaw, hia, ↓reduceIte, Pi.sub_apply, raw, dite_eq_left h1]
      have hlimb_sub : ∀ (a b : QM31) (l : Fin 4), limb a l - limb b l = limb (a - b) l := by
        intro a b l; fin_cases l <;> rfl
      exact hlimb_sub _ _ _
    · by_cases h2 : i.val < 46
      · simp only [eR112T, Equiv.coe_fn_mk, dite_eq_right h1, dite_eq_left h2]
        have hq := hPA_query ⟨i.val - 24, by omega⟩ ⟨2, by omega⟩ (Sum.inl j)
          (traceB23K j.val) ⟨traceB23S j.val, hs0_lt⟩ hm.1 hm.2.1
        rw [hq]
        have hne3 : (⟨2, by omega⟩ : Fin 4) ≠ ⟨3, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hiff : (⟨traceB23S j.val, hs0_lt⟩ : Fin 4) = ⟨2, by omega⟩ ↔ traceB23S j.val = 2 :=
          ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
        rw [ite_eq_right hne3, sub_zero]
        by_cases hs2 : traceB23S j.val = 2
        · rw [ite_eq_left (hiff.mpr hs2), ite_eq_left hs2]
        · rw [ite_eq_right (fun h => hs2 (hiff.mp h)), ite_eq_right hs2]
      · simp only [eR112T, Equiv.coe_fn_mk, dite_eq_right h1, dite_eq_right h2]
        have hq := hPA_query ⟨i.val - 46, by omega⟩ ⟨3, by omega⟩ (Sum.inl j)
          (traceB23K j.val) ⟨traceB23S j.val, hs0_lt⟩ hm.1 hm.2.1
        rw [hq, ite_eq_left rfl]
        have hiff : (⟨traceB23S j.val, hs0_lt⟩ : Fin 4) = ⟨3, by omega⟩ ↔ traceB23S j.val = 3 :=
          ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
        apply congrArg (· - PTOP.ProtocolRecords.lineBasis 255 (nativeLineNode (x.queries ⟨i.val - 46, by omega⟩).val))
        by_cases hs3 : traceB23S j.val = 3
        · rw [ite_eq_left (hiff.mpr hs3), ite_eq_left hs3]
        · rw [ite_eq_right (fun h => hs3 (hiff.mp h)), ite_eq_right hs3]
  have hM_diag : ∀ s : Fin 2,
      (Matrix.of fun q j : Fin 22 => M (Sum.inr (s, q)) (Sum.inr (s, j))).det ≠ 0 := by
    intro s
    have hfac : (Matrix.of fun q j : Fin 22 => M (Sum.inr (s, q)) (Sum.inr (s, j))) =
        Matrix.diagonal (fun q : Fin 22 => PTOP.ProtocolRecords.lineBasis 192 (nativeLineNode (x.queries q).val)) *
          traceV0Mat (fun q => nativeLineNode (x.queries q).val) := by
      ext q j
      simp only [Matrix.of_apply, Matrix.diagonal_mul, traceV0Mat, M]
      have hm := allRangeAuxG_mem 8 0 22 _ (by decide) traceS01_meta_ok j.val (Nat.zero_le _) j.isLt
      simp only [decide_eq_true_eq] at hm
      have hs_lt : s.val < 4 := by omega
      have htau : tau (4 * (192 + traceV0J.getD j.val 0) + s.val) = (traceColRow (Sum.inr (s, j))).val := by
        fin_cases s
        · simpa [traceColRow] using hm.2.2.1
        · simpa [traceColRow] using hm.2.2.2
      have hk : 4 * (192 + traceV0J.getD j.val 0) + s.val < 1024 := by omega
      have hq := hPA_query q ⟨s.val, hs_lt⟩ (Sum.inr (s, j)) (192 + traceV0J.getD j.val 0) ⟨s.val, hs_lt⟩ hk htau
      change PA ⟨24 + 4 * q.val + s.val, by omega⟩ (Sum.inr (s, j)) = _
      rw [hq]
      have hne3 : (⟨s.val, hs_lt⟩ : Fin 4) ≠ ⟨3, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      simp only [↓reduceIte, hne3, sub_zero]
      exact lineBasis_192_add (traceV0J.getD j.val 0) hm.1 (nativeLineNode (x.queries q).val)
    rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ => lineBasis_192_nativeLineNode_ne_zero _) hv0
  have hM_det : M.det ≠ 0 :=
    block_upper3_det_ne_zero M hM_bl hM_bo (by rw [hM_b23]; exact hb23) hM_diag
  -- Conclude that the 112 columns `balancedRaw c 1023 (traceColRow col)` span all of `Fin 112 → M31`
  have hspan_top : Submodule.span M31 (Set.range (fun col : Fin 68 ⊕ Fin 2 × Fin 22 =>
      balancedRaw c 1023 (traceColRow col))) = ⊤ := by
    have hA_col_lin : LinearIndependent M31 (fun col => fun k : Fin 112 => A k col) := by
      have hM_col : LinearIndependent M31 (fun col => fun r => M r col) := by
        have hMt : M.transpose.det ≠ 0 := by rwa [Matrix.det_transpose]
        exact Matrix.linearIndependent_rows_of_det_ne_zero (A := M.transpose) hMt
      -- `M` is `eR112T` row-permutation of `P * A`
      rw [Fintype.linearIndependent_iff] at hM_col ⊢
      intro g hg
      apply hM_col g
      funext r
      have hPM : (∑ col, g col • M r col) = (P.mulVec (∑ col, g col • fun k => A k col)) (eR112T r) := by
        rw [Matrix.mulVec_sum]
        simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun col _ => ?_
        apply congrArg (g col * ·)
        simp only [M, PA, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have hsum0 : (∑ col, g col • fun k => A k col) = 0 := by
        funext k
        have hk := congrFun hg k
        simpa [Finset.sum_apply, Pi.smul_apply, A] using hk
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
      rw [hPM, hsum0, Matrix.mulVec_zero, Pi.zero_apply]
    have hcard : Fintype.card (Fin 68 ⊕ Fin 2 × Fin 22) = Module.finrank M31 (Fin 112 → M31) := by
      simp
    exact hA_col_lin.span_eq_top_of_card_eq_finrank hcard
  -- Therefore for every lane, `(eligibleRows lane).map (balancedRaw c 1023)` has search rank 112
  intro lane
  left
  have hcast : (fun r (k : Fin 112) => balancedRaw c 1023 r (Fin.castLE le_rfl k)) =
      fun r => balancedRaw c 1023 r := rfl
  change (searchColumns ((eligibleRows lane).map (fun r (k : Fin 112) => balancedRaw c 1023 r (Fin.castLE le_rfl k)))).rank = 112
  rw [hcast, PTOP.SearchRank.searchColumns_rank_eq]
  have hsub : Submodule.span M31 (Set.range (fun col : Fin 68 ⊕ Fin 2 × Fin 22 =>
      balancedRaw c 1023 (traceColRow col))) ≤
      Submodule.span M31 {v | v ∈ (eligibleRows lane).map (balancedRaw c 1023)} := by
    rw [Submodule.span_le]
    rintro _ ⟨col, rfl⟩
    exact Submodule.subset_span (List.mem_map.mpr ⟨traceColRow col, traceColRow_mem_eligible lane col, rfl⟩)
  rw [hspan_top, top_le_iff] at hsub
  rw [hsub, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-! ## 3. Native `262,144`-node Schwartz-Zippel wrappers (single-block & two-block) -/

private theorem card_filter_dec_irrel_t {α : Type*} (s : Finset α) (p : α → Prop)
    (d1 d2 : DecidablePred p) :
    (@Finset.filter α p d1 s).card = (@Finset.filter α p d2 s).card := by
  congr 1; ext x; simp

private theorem card_emb_le_piFinset_image {K : Type*} {n N : ℕ} [DecidableEq K]
    (f : Fin N → K) (hf : Function.Injective f)
    (Q : (Fin n → K) → Prop) [DecidablePred Q]
    [DecidablePred (fun q : Fin n ↪ Fin N => Q (fun i => f (q i)))] :
    (Finset.univ.filter (fun q : Fin n ↪ Fin N => Q (fun i => f (q i)))).card ≤
      ((Fintype.piFinset (fun _ : Fin n => Finset.univ.image f)).filter Q).card := by
  let g : (Fin n ↪ Fin N) → (Fin n → K) := fun q i => f (q i)
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ h
    ext i
    exact congrArg Fin.val (hf (congrFun h i))
  refine Finset.card_le_card_of_injOn g ?_ (fun _ _ _ _ h => hg_inj h)
  intro q hq
  rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢
  exact ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem f (Finset.mem_univ (q i)), hq.2⟩

theorem failFrac_native262144_sz_le
    (P : MvPolynomial (Fin 22) M31) (d : ℕ) (hdeg : P.totalDegree ≤ d) (hne : P ≠ 0) :
    failFrac (fun q : Fin 22 ↪ Fin (4 * 65536) =>
      MvPolynomial.eval (fun i => nativeLineNode (q i).val) P = 0) ≤
      ((1001 : NNRat) / 1000) * ((d : NNRat) / 262144) := by
  let f : Fin (4 * 65536) → M31 := fun n => nativeLineNode n.val
  have hf : Function.Injective f := nativeLineNode_injective_fin262144
  let S1 : Finset M31 := Finset.univ.image f
  have hS1 : S1.card = 262144 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hne S1
  rw [hS1] at hsz
  set N22 : NNRat := (262144 : NNRat) ^ 22
  set D22 : NNRat := ((Nat.descFactorial 262144 22 : ℕ) : NNRat)
  have hNpos : (0 : NNRat) < N22 := pow_pos (by norm_num) 22
  have hDpos : (0 : NNRat) < D22 := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by decide))
  have hbox_le : (((Fintype.piFinset (fun _ : Fin 22 => S1)).filter
      (fun v => MvPolynomial.eval v P = 0)).card : NNRat) ≤ ((d : NNRat) / 262144) * N22 := by
    rw [card_filter_dec_irrel_t _ _ _ _]
    have hdegQ : (P.totalDegree : NNRat) ≤ (d : NNRat) := Nat.cast_le.mpr hdeg
    have h1 := hsz.trans (div_le_div_of_nonneg_right hdegQ (by positivity))
    exact (div_le_iff₀ hNpos).mp h1
  have hcard : (Finset.univ.filter (fun q : Fin 22 ↪ Fin (4 * 65536) =>
      MvPolynomial.eval (fun i => f (q i)) P = 0)).card ≤
      ((Fintype.piFinset (fun _ : Fin 22 => S1)).filter (fun v => MvPolynomial.eval v P = 0)).card := by
    rw [card_filter_dec_irrel_t Finset.univ _ _ _]
    exact card_emb_le_piFinset_image f hf (fun v => MvPolynomial.eval v P = 0)
  unfold failFrac
  have htot : (Fintype.card (Fin 22 ↪ Fin (4 * 65536)) : NNRat) = D22 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [htot]
  have hnum : ((Finset.univ.filter (fun q : Fin 22 ↪ Fin (4 * 65536) =>
      MvPolynomial.eval (fun i => f (q i)) P = 0)).card : NNRat) ≤ ((d : NNRat) / 262144) * N22 :=
    (by exact_mod_cast hcard : ((Finset.univ.filter _).card : NNRat) ≤ _).trans hbox_le
  calc ((Finset.univ.filter _).card : NNRat) / D22
      ≤ (((d : NNRat) / 262144) * N22) / D22 := div_le_div_of_nonneg_right hnum (le_of_lt hDpos)
    _ = (N22 / D22) * ((d : NNRat) / 262144) := by rw [mul_div_assoc, mul_comm]
    _ ≤ ((1001 : NNRat) / 1000) * ((d : NNRat) / 262144) :=
        mul_le_mul_of_nonneg_right emb_prod_ratio_262144_22 (by positivity)

theorem failFrac_native262144_chal48_sz_le
    (P : MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)) (d1 d2 : ℕ)
    (hd1 : P.totalDegree ≤ d1) (hd2 : coeffDeg P ≤ d2) (hne : P ≠ 0) :
    failFrac (fun x : AttemptChallenge =>
      evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec48Of x) P = 0) ≤
      ((1001 : NNRat) / 1000) * ((d1 : NNRat) / 262144 + (d2 : NNRat) / (FieldInstance54.P : NNRat)) := by
  let f : Fin (4 * 65536) → M31 := fun n => nativeLineNode n.val
  have hf : Function.Injective f := nativeLineNode_injective_fin262144
  have h48 := @failFrac_of_queries_chal48
    (fun q y => evalTwo (fun i => f (q i)) y P = 0)
    (Classical.decPred _) (Classical.decPred _)
  rw [failFrac_dec_irrel _ _ (Classical.decPred _), h48]
  let S1 : Finset M31 := Finset.univ.image f
  let S2 : Finset M31 := Finset.univ
  have hS1 : S1.card = 262144 := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  have hS2 : S2.card = FieldInstance54.P := by
    simp [S2, FieldInstance54.M31, ZMod.card, FieldInstance54.P]
  have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by omega)
  have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by rw [hS2]; decide)
  have hSZ2 := schwartz_zippel_two_block (K := M31) (n₁ := 22) (n₂ := 48)
    P d1 d2 hd1 hd2 hne S1 S2 hS1_ne hS2_ne
  rw [hS1, hS2] at hSZ2
  let Pbox := Fintype.piFinset (fun _ : Fin 22 => S1) ×ˢ Fintype.piFinset (fun _ : Fin 48 => S2)
  have hcard_emb : (Finset.univ.filter (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31) =>
      evalTwo (fun i => f (p.1 i)) p.2 P = 0)).card ≤
      (Pbox.filter (fun xy => evalTwo xy.1 xy.2 P = 0)).card := by
    have hL : (Finset.univ.filter (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31) =>
        evalTwo (fun i => f (p.1 i)) p.2 P = 0)).card =
        ∑ y : Fin 48 → M31, (Finset.univ.filter (fun q : Fin 22 ↪ Fin (4 * 65536) =>
          evalTwo (fun i => f (q i)) y P = 0)).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
    have hR : (Pbox.filter (fun xy => evalTwo xy.1 xy.2 P = 0)).card =
        ∑ y : Fin 48 → M31,
          ((Fintype.piFinset (fun _ : Fin 22 => S1)).filter (fun v => evalTwo v y P = 0)).card := by
      have hTuniv : Fintype.piFinset (fun _ : Fin 48 => S2) = Finset.univ := by ext y; simp [S2]
      rw [show Pbox = Fintype.piFinset (fun _ : Fin 22 => S1) ×ˢ Finset.univ by simp [Pbox, hTuniv]]
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y _ => by rw [Finset.card_filter]
    rw [hL, hR]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [card_filter_dec_irrel_t Finset.univ _ _ _]
    exact card_emb_le_piFinset_image f hf (fun v => evalTwo v y P = 0)
  have hPpos : (0 : NNRat) < (FieldInstance54.P : NNRat) := by unfold FieldInstance54.P; positivity
  set P48 : NNRat := (FieldInstance54.P : NNRat) ^ 48
  set N22 : NNRat := (262144 : NNRat) ^ 22
  set D22 : NNRat := ((Nat.descFactorial 262144 22 : ℕ) : NNRat)
  have hN22pos : (0 : NNRat) < N22 := pow_pos (by norm_num) 22
  have hP48pos : (0 : NNRat) < P48 := pow_pos hPpos 48
  have hdesc_pos : (0 : NNRat) < D22 := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by decide))
  set rate : NNRat := (d1 : NNRat) / 262144 + (d2 : NNRat) / (FieldInstance54.P : NNRat)
  have hbox_le : ((Pbox.filter (fun xy => evalTwo xy.1 xy.2 P = 0)).card : NNRat) ≤
      rate * (N22 * P48) := by
    rw [card_filter_dec_irrel_t Pbox _ _ _]
    exact (div_le_iff₀ (mul_pos hN22pos hP48pos)).mp hSZ2
  unfold failFrac
  have hcard_tot : ((Fintype.card ((Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31)) : ℕ) : NNRat) =
      D22 * P48 := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_fin]
    have hM31 : Fintype.card M31 = FieldInstance54.P := by
      simp [FieldInstance54.M31, ZMod.card, FieldInstance54.P]
    rw [hM31]; push_cast; rfl
  rw [hcard_tot]
  have hnum_le : ((Finset.univ.filter (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31) =>
      evalTwo (fun i => f (p.1 i)) p.2 P = 0)).card : NNRat) ≤ rate * (N22 * P48) :=
    (by exact_mod_cast hcard_emb : ((Finset.univ.filter _).card : NNRat) ≤ _).trans hbox_le
  have hstep : ((Finset.univ.filter (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31) =>
      evalTwo (fun i => f (p.1 i)) p.2 P = 0)).card : NNRat) / (D22 * P48) ≤
      (rate * (N22 * P48)) / (D22 * P48) :=
    div_le_div_of_nonneg_right hnum_le (le_of_lt (mul_pos hdesc_pos hP48pos))
  have hcancel : (rate * (N22 * P48)) / (D22 * P48) = (N22 / D22) * rate := by
    rw [← mul_assoc, mul_div_mul_right _ _ (ne_of_gt hP48pos), mul_div_assoc, mul_comm rate]
  rw [card_filter_dec_irrel_t Finset.univ (fun p : (Fin 22 ↪ Fin (4 * 65536)) × (Fin 48 → M31) =>
        evalTwo (fun i => f (p.1 i)) p.2 P = 0) _ _]
  exact hstep.trans (hcancel ▸ mul_le_mul_of_nonneg_right emb_prod_ratio_262144_22 (by positivity))

/-! ## 4. `V0` (`22×22` over `M31`, degree `≤ 583` on `S₁²²`) -/

noncomputable def traceV0Poly : Matrix (Fin 22) (Fin 22) (MvPolynomial (Fin 22) M31) :=
  Matrix.of fun q j => linePolyMv (traceV0J.getD j.val 0) (MvPolynomial.X q)

private theorem eval_linePolyMv_m31 (v : Fin 22 → M31) (k : ℕ) (q : Fin 22) :
    MvPolynomial.eval v (linePolyMv k (MvPolynomial.X q)) = PTOP.ProtocolRecords.lineBasis k (v q) := by
  have h1 : ∀ (n : ℕ) (p : MvPolynomial (Fin 22) M31),
      MvPolynomial.eval v (linePolyMv n p) = PTOP.ProtocolRecords.lineBasis n (MvPolynomial.eval v p) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p
      conv_lhs => rw [linePolyMv]
      conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
      by_cases hn : n = 0
      · simp [hn]
      · rw [dite_eq_right hn, ite_eq_right hn, map_mul,
            ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))]
        simp only [map_sub, map_mul, map_ofNat, map_one]
        by_cases hm : n % 2 = 0 <;> simp [hm]
  rw [h1, MvPolynomial.eval_X]

private theorem traceV0Poly_eval (u : Fin 22 → M31) :
    MvPolynomial.eval u traceV0Poly.det = (traceV0Mat u).det := by
  rw [← map_det_eq (MvPolynomial.eval u) traceV0Poly]
  congr 1; ext q j
  simp only [Matrix.map_apply, traceV0Poly, traceV0Mat, Matrix.of_apply]
  exact eval_linePolyMv_m31 u _ q

private theorem traceV0Poly_det_deg : traceV0Poly.det.totalDegree ≤ 583 := by
  have hsum : (∑ j : Fin 22, traceV0J.getD j.val 0) = 583 := by decide
  rw [← hsum]
  refine det_totalDegree_le_cols_t traceV0Poly (fun j => traceV0J.getD j.val 0) fun q j => ?_
  simp only [traceV0Poly, Matrix.of_apply]
  exact (linePolyMv_totalDegree_le_t _ _).trans (by
    have hx : (MvPolynomial.X q : MvPolynomial (Fin 22) M31).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    simpa using Nat.mul_le_mul_left _ hx)

private theorem dotMod_eq_dotModQ (a b : List ℕ) (hlen : a.length = b.length) :
    TraceCert.dotMod a b % 2147483647 = dotModQ 2147483647 a b % 2147483647 := by
  have h1 : TraceCert.dotMod a b = dotModAuxG 2147483647 0 a b := by
    have haux : ∀ acc x y, TraceCert.dotModAux acc x y = dotModAuxG 2147483647 acc x y := by
      intro acc x y
      induction x generalizing acc y with
      | nil => cases y <;> rfl
      | cons hd tl ih =>
        cases y with
        | nil => rfl
        | cons hd2 tl2 => exact ih _ tl2
    exact haux 0 a b
  rw [h1]
  have haux : ∀ (x y : List ℕ) (acc : ℕ), x.length = y.length →
      dotModAuxG 2147483647 acc x y % 2147483647 =
        (List.zipWith (· * ·) x y).foldl (fun s v => (s + v) % 2147483647) (acc % 2147483647) % 2147483647 := by
    intro x
    induction x with
    | nil => intro y acc hl; cases y <;> simp [dotModAuxG]
    | cons hx xs ih =>
      intro y acc hl
      cases y with
      | nil => simp at hl
      | cons hy ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        simp only [dotModAuxG, List.zipWith_cons_cons, List.foldl_cons]
        have hmod : (acc % 2147483647 + hx * hy) % 2147483647 = (acc + hx * hy) % 2147483647 :=
          Nat.mod_add_mod _ _ _
        rw [hmod]
        have hstep := ih ys ((acc + hx * hy) % 2147483647) hl
        rw [Nat.mod_mod] at hstep
        exact hstep
  have hz := haux a b 0 hlen
  simp only [Nat.zero_mod] at hz
  exact hz

private theorem lineBasisNat_cast (n x : ℕ) (hn : n < 1024) :
    ((TraceCert.lineBasisNat n x : ℕ) : M31) = PTOP.ProtocolRecords.lineBasis n (x : M31) := by
  have haux : ∀ (fuel k v : ℕ), k < 2 ^ fuel →
      ((TraceCert.lineBasisNatAux fuel k v : ℕ) : M31) = PTOP.ProtocolRecords.lineBasis k (v : M31) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k v hk
      have hk0 : k = 0 := by omega
      subst hk0
      unfold TraceCert.lineBasisNatAux PTOP.ProtocolRecords.lineBasis
      simp
    | succ f ih =>
      intro k v hk
      rw [TraceCert.lineBasisNatAux, PTOP.ProtocolRecords.lineBasis]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceIte]
        have hlt : k / 2 < 2 ^ f := by
          have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
          omega
        change (((AspisG34.G4aNat.mulP _ _) : ℕ) : M31) = _
        rw [mulP_cast, ih (k / 2) _ hlt]
        have hnx : ((TraceCert.subP (TraceCert.mulP 2 (TraceCert.mulP v v)) 1 : ℕ) : M31) =
            2 * (v : M31) * (v : M31) - 1 := by
          change (((AspisG34.G4aNat.subP (AspisG34.G4aNat.mulP 2 (AspisG34.G4aNat.mulP v v)) 1) : ℕ) : M31) = _
          rw [subP_cast, mulP_cast, mulP_cast]
          simp only [Nat.cast_ofNat, Nat.cast_one]; ring
        rw [hnx]
        by_cases hev : k % 2 = 0
        · simp [hev]
        · simp only [hev, ↓reduceIte, ZMod.natCast_mod]
  exact haux 11 n x (by omega)

private theorem traceV0Poly_det_ne_zero : traceV0Poly.det ≠ 0 := by
  intro h0
  let v : Fin 22 → M31 := fun q => ((2 + q.val : ℕ) : M31)
  have hev : (traceV0Mat v).det = 0 := by
    rw [← traceV0Poly_eval v, h0, map_zero]
  have hmat : traceV0Mat v =
      Matrix.of fun q j : Fin 22 => (((traceV0A.getD q.val []).getD j.val 0 : ℕ) : M31) := by
    ext q j
    simp only [traceV0Mat, Matrix.of_apply, v]
    have hrow := List.all_eq_true.mp traceV0A_nat_ok q.val (List.mem_range.mpr q.isLt)
    have hent := beq_iff_eq.mp (List.all_eq_true.mp hrow j.val (List.mem_range.mpr j.isLt))
    have hj_lt : traceV0J.getD j.val 0 < 1024 := by
      have hm := allRangeAuxG_mem 8 0 22 _ (by decide) traceS01_meta_ok j.val (Nat.zero_le _) j.isLt
      simp only [decide_eq_true_eq] at hm; omega
    rw [hent, lineBasisNat_cast _ _ hj_lt]
  have hne : (Matrix.of fun q j : Fin 22 => (((traceV0A.getD q.val []).getD j.val 0 : ℕ) : M31)).det ≠ 0 := by
    have hd := traceV0_dims
    have hA : ∀ i : Fin 22, (traceV0A.getD i.val []).length = 22 := by
      intro i
      have hi := (List.all_eq_true.mp hd.2.2) i.val (List.mem_range.mpr i.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq] at hi; exact hi.1
    have hBT : ∀ j : Fin 22, (traceV0BT.getD j.val []).length = 22 := by
      intro j
      have hj := (List.all_eq_true.mp hd.2.2) j.val (List.mem_range.mpr j.isLt)
      simp only [Bool.and_eq_true, beq_iff_eq] at hj; exact hj.2
    have hokQ : ∀ i : Fin 22,
        (List.range 22).all (fun j =>
          dotModQ 2147483647 (traceV0A.getD i.val []) (traceV0BT.getD j []) == if i.val == j then 1 else 0) = true := by
      intro i
      rw [List.all_eq_true]
      intro j hj
      have hjlt : j < 22 := List.mem_range.mp hj
      have hi := List.all_eq_true.mp traceV0_ok i.val (List.mem_range.mpr i.isLt)
      have hij := beq_iff_eq.mp (List.all_eq_true.mp hi j hj)
      have hdm := dotMod_eq_dotModQ (traceV0A.getD i.val []) (traceV0BT.getD j [])
        (by rw [hA i, hBT ⟨j, hjlt⟩])
      rw [hij] at hdm
      -- `dotModQ 2147483647 a b < 2147483647` when non-empty
      have hdm_lt : dotModQ 2147483647 (traceV0A.getD i.val []) (traceV0BT.getD j []) < 2147483647 := by
        unfold dotModQ
        have hfold_lt : ∀ (xs : List ℕ) (acc : ℕ), acc < 2147483647 →
            xs.foldl (fun s x => (s + x) % 2147483647) acc < 2147483647 := by
          intro xs
          induction xs with
          | nil => intro acc ha; exact ha
          | cons _ tl ih => intro acc _; exact ih _ (Nat.mod_lt _ (by decide))
        exact hfold_lt _ 0 (by decide)
      rw [Nat.mod_eq_of_lt hdm_lt] at hdm
      have hrhs_lt : (if i.val == j then 1 else 0) < 2147483647 := by split_ifs <;> decide
      rw [Nat.mod_eq_of_lt hrhs_lt] at hdm
      exact beq_iff_eq.mpr hdm.symm
    exact det_ne_zero_of_rowfn_inv (P := 2147483647)
      (fun i => traceV0A.getD i []) (fun j => traceV0BT.getD j []) hA hBT hokQ
  rw [hmat] at hev
  exact hne hev

theorem trace_v0_real_failFrac_le :
    failFrac (fun x : AttemptChallenge =>
      (traceV0Mat (fun q => nativeLineNode (x.queries q).val)).det = 0) ≤
      ((1001 : NNRat) / 1000) * ((583 : NNRat) / 262144) := by
  rw [failFrac_of_queries (fun q => (traceV0Mat (fun i => nativeLineNode (q i).val)).det = 0)]
  rw [failFrac_congr _ (fun q : Fin 22 ↪ Fin (4 * 65536) =>
    MvPolynomial.eval (fun i => nativeLineNode (q i).val) traceV0Poly.det = 0) fun q => by
      rw [traceV0Poly_eval]]
  exact (failFrac_dec_irrel _ _ _).trans_le
    (failFrac_native262144_sz_le traceV0Poly.det 583 traceV0Poly_det_deg traceV0Poly_det_ne_zero)

/-! ## 5. `blockDiagClear68` and `B23` (`68×68` over `M31`, degrees `(8411, 8600)`) -/

def blockDiagClear68 {R : Type*} [CommRing R] (d0 d1 : QRing R) : Matrix (Fin 68) (Fin 68) R :=
  Matrix.of fun i j =>
    if h16 : 16 ≤ i.val ∧ i.val < 20 then
      if h16' : 16 ≤ j.val ∧ j.val < 20 then
        QRing.mulMat4 d0 ⟨i.val - 16, by omega⟩ ⟨j.val - 16, by omega⟩
      else 0
    else if h20 : 20 ≤ i.val ∧ i.val < 24 then
      if h20' : 20 ≤ j.val ∧ j.val < 24 then
        QRing.mulMat4 d1 ⟨i.val - 20, by omega⟩ ⟨j.val - 20, by omega⟩
      else 0
    else if i = j then 1 else 0

private theorem blockDiagClear68_mul_lt16 {R : Type*} [CommRing R] (d0 d1 : QRing R)
    (M : Matrix (Fin 68) (Fin 68) R) (i j : Fin 68) (hi : i.val < 16) :
    (blockDiagClear68 d0 d1 * M) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [blockDiagClear68, show ¬ (16 ≤ i.val ∧ i.val < 20) by omega,
      show ¬ (20 ≤ i.val ∧ i.val < 24) by omega]
  · intro k _ hki
    simp [blockDiagClear68, show ¬ (16 ≤ i.val ∧ i.val < 20) by omega,
      show ¬ (20 ≤ i.val ∧ i.val < 24) by omega, hki.symm]
  · intro hm; exact absurd (Finset.mem_univ i) hm

private theorem blockDiagClear68_mul_ge24 {R : Type*} [CommRing R] (d0 d1 : QRing R)
    (M : Matrix (Fin 68) (Fin 68) R) (i j : Fin 68) (hi : 24 ≤ i.val) :
    (blockDiagClear68 d0 d1 * M) i j = M i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [blockDiagClear68, show ¬ (16 ≤ i.val ∧ i.val < 20) by omega,
      show ¬ (20 ≤ i.val ∧ i.val < 24) by omega]
  · intro k _ hki
    simp [blockDiagClear68, show ¬ (16 ≤ i.val ∧ i.val < 20) by omega,
      show ¬ (20 ≤ i.val ∧ i.val < 24) by omega, hki.symm]
  · intro hm; exact absurd (Finset.mem_univ i) hm

private theorem blockDiagClear68_mul_16_19 {R : Type*} [CommRing R] (d0 d1 : QRing R)
    (M : Matrix (Fin 68) (Fin 68) R) (l : Fin 4) (j : Fin 68) :
    (blockDiagClear68 d0 d1 * M) ⟨16 + l.val, by omega⟩ j =
      ((QRing.mulMat4 d0).mulVec fun t : Fin 4 => M ⟨16 + t.val, by omega⟩ j) l := by
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hsub : ∀ k : Fin 68, ¬ (16 ≤ k.val ∧ k.val < 20) →
      blockDiagClear68 d0 d1 ⟨16 + l.val, by omega⟩ k * M k j = 0 := by
    intro k hk
    simp [blockDiagClear68, show 16 ≤ 16 + l.val ∧ 16 + l.val < 20 by omega, hk]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun k : Fin 68 => 16 ≤ k.val ∧ k.val < 20))
      (fun k _ hk => hsub k (by simpa using hk))]
  refine (Finset.sum_bij (fun (t : Fin 4) _ => (⟨16 + t.val, by omega⟩ : Fin 68))
    (fun t _ => by simp; omega)
    (fun t1 _ t2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.val - 16, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun t _ => by
      unfold blockDiagClear68
      simp only [Matrix.of_apply,
        show 16 ≤ 16 + l.val ∧ 16 + l.val < 20 by omega,
        show 16 ≤ 16 + t.val ∧ 16 + t.val < 20 by omega, and_self, ↓reduceDIte]
      have hl : (⟨16 + l.val - 16, by omega⟩ : Fin 4) = l := Fin.ext (by dsimp; omega)
      have ht : (⟨16 + t.val - 16, by omega⟩ : Fin 4) = t := Fin.ext (by dsimp; omega)
      rw [hl, ht])).symm

private theorem blockDiagClear68_mul_20_23 {R : Type*} [CommRing R] (d0 d1 : QRing R)
    (M : Matrix (Fin 68) (Fin 68) R) (l : Fin 4) (j : Fin 68) :
    (blockDiagClear68 d0 d1 * M) ⟨20 + l.val, by omega⟩ j =
      ((QRing.mulMat4 d1).mulVec fun t : Fin 4 => M ⟨20 + t.val, by omega⟩ j) l := by
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hsub : ∀ k : Fin 68, ¬ (20 ≤ k.val ∧ k.val < 24) →
      blockDiagClear68 d0 d1 ⟨20 + l.val, by omega⟩ k * M k j = 0 := by
    intro k hk
    simp [blockDiagClear68, show ¬ (16 ≤ 20 + l.val ∧ 20 + l.val < 20) by omega,
      show 20 ≤ 20 + l.val ∧ 20 + l.val < 24 by omega, hk]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun k : Fin 68 => 20 ≤ k.val ∧ k.val < 24))
      (fun k _ hk => hsub k (by simpa using hk))]
  refine (Finset.sum_bij (fun (t : Fin 4) _ => (⟨20 + t.val, by omega⟩ : Fin 68))
    (fun t _ => by simp; omega)
    (fun t1 _ t2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.val - 20, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun t _ => by
      unfold blockDiagClear68
      simp only [Matrix.of_apply,
        show ¬ (16 ≤ 20 + l.val ∧ 20 + l.val < 20) by omega,
        show 20 ≤ 20 + l.val ∧ 20 + l.val < 24 by omega,
        show 20 ≤ 20 + t.val ∧ 20 + t.val < 24 by omega, and_self, ↓reduceDIte]
      have hl : (⟨20 + l.val - 20, by omega⟩ : Fin 4) = l := Fin.ext (by dsimp; omega)
      have ht : (⟨20 + t.val - 20, by omega⟩ : Fin 4) = t := Fin.ext (by dsimp; omega)
      rw [hl, ht])).symm

private theorem blockDiagClear68_one {R : Type*} [CommRing R] :
    blockDiagClear68 (1 : QRing R) 1 = 1 := by
  ext i j
  unfold blockDiagClear68
  simp only [Matrix.of_apply, Matrix.one_apply, QRing.mulMat4_one]
  by_cases hi16 : 16 ≤ i.val ∧ i.val < 20
  · rw [dite_eq_left hi16]
    by_cases hj16 : 16 ≤ j.val ∧ j.val < 20
    · rw [dite_eq_left hj16]
      have hiff : (⟨i.val - 16, by omega⟩ : Fin 4) = ⟨j.val - 16, by omega⟩ ↔ i = j := by
        constructor
        · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
        · intro h; subst h; rfl
      simp [hiff]
    · rw [dite_eq_right hj16, ite_eq_right (fun (h : i = j) => hj16 (h ▸ hi16))]
  · rw [dite_eq_right hi16]
    by_cases hi20 : 20 ≤ i.val ∧ i.val < 24
    · rw [dite_eq_left hi20]
      by_cases hj20 : 20 ≤ j.val ∧ j.val < 24
      · rw [dite_eq_left hj20]
        have hiff : (⟨i.val - 20, by omega⟩ : Fin 4) = ⟨j.val - 20, by omega⟩ ↔ i = j := by
          constructor
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro h; subst h; rfl
        simp [hiff]
      · rw [dite_eq_right hj20, ite_eq_right (fun (h : i = j) => hj20 (h ▸ hi20))]
    · rw [dite_eq_right hi20]

private theorem blockDiagClear68_mul_self {R : Type*} [CommRing R] (z0 z1 w0 w1 : QRing R) :
    blockDiagClear68 z0 z1 * blockDiagClear68 w0 w1 = blockDiagClear68 (z0 * w0) (z1 * w1) := by
  ext i j
  by_cases hi16 : i.val < 16
  · rw [blockDiagClear68_mul_lt16 _ _ _ _ _ hi16]
    unfold blockDiagClear68
    simp [show ¬(16 ≤ i.val ∧ i.val < 20) by omega, show ¬(20 ≤ i.val ∧ i.val < 24) by omega]
  · by_cases hi20 : i.val < 20
    · have hi_eq : i = ⟨16 + (i.val - 16), by omega⟩ := Fin.ext (by dsimp; omega)
      conv_lhs => rw [hi_eq]
      rw [blockDiagClear68_mul_16_19 z0 z1 _ ⟨i.val - 16, by omega⟩ j]
      by_cases hj : 16 ≤ j.val ∧ j.val < 20
      · have hvec : (fun t : Fin 4 => blockDiagClear68 w0 w1 ⟨16 + t.val, by omega⟩ j) =
            (fun t : Fin 4 => QRing.mulMat4 w0 t ⟨j.val - 16, by omega⟩) := by
          funext t; unfold blockDiagClear68
          simp only [Matrix.of_apply, show 16 ≤ 16 + t.val ∧ 16 + t.val < 20 by omega, hj,
            and_self, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        rw [hvec]; unfold blockDiagClear68
        simp only [Matrix.of_apply, show 16 ≤ i.val ∧ i.val < 20 by omega, hj, and_self, ↓reduceDIte,
          QRing.mulMat4_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      · have hvec : (fun t : Fin 4 => blockDiagClear68 w0 w1 ⟨16 + t.val, by omega⟩ j) = 0 := by
          funext t; unfold blockDiagClear68
          simp [show 16 ≤ 16 + t.val ∧ 16 + t.val < 20 by omega, hj]
        rw [hvec, Matrix.mulVec_zero, Pi.zero_apply]; unfold blockDiagClear68
        simp [show 16 ≤ i.val ∧ i.val < 20 by omega, hj]
    · by_cases hi24 : i.val < 24
      · have hi_eq : i = ⟨20 + (i.val - 20), by omega⟩ := Fin.ext (by dsimp; omega)
        conv_lhs => rw [hi_eq]
        rw [blockDiagClear68_mul_20_23 z0 z1 _ ⟨i.val - 20, by omega⟩ j]
        by_cases hj : 20 ≤ j.val ∧ j.val < 24
        · have hvec : (fun t : Fin 4 => blockDiagClear68 w0 w1 ⟨20 + t.val, by omega⟩ j) =
              (fun t : Fin 4 => QRing.mulMat4 w1 t ⟨j.val - 20, by omega⟩) := by
            funext t; unfold blockDiagClear68
            simp only [Matrix.of_apply, show ¬(16 ≤ 20 + t.val ∧ 20 + t.val < 20) by omega,
              show 20 ≤ 20 + t.val ∧ 20 + t.val < 24 by omega, hj, and_self, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          rw [hvec]; unfold blockDiagClear68
          simp only [Matrix.of_apply, show ¬(16 ≤ i.val ∧ i.val < 20) by omega,
            show 20 ≤ i.val ∧ i.val < 24 by omega, hj, and_self, ↓reduceDIte,
            QRing.mulMat4_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        · have hvec : (fun t : Fin 4 => blockDiagClear68 w0 w1 ⟨20 + t.val, by omega⟩ j) = 0 := by
            funext t; unfold blockDiagClear68
            simp [show ¬(16 ≤ 20 + t.val ∧ 20 + t.val < 20) by omega,
              show 20 ≤ 20 + t.val ∧ 20 + t.val < 24 by omega, hj]
          rw [hvec, Matrix.mulVec_zero, Pi.zero_apply]; unfold blockDiagClear68
          simp [show ¬(16 ≤ i.val ∧ i.val < 20) by omega,
            show 20 ≤ i.val ∧ i.val < 24 by omega, hj]
      · rw [blockDiagClear68_mul_ge24 _ _ _ _ _ (by omega)]
        unfold blockDiagClear68
        simp [show ¬(16 ≤ i.val ∧ i.val < 20) by omega, show ¬(20 ≤ i.val ∧ i.val < 24) by omega]

private theorem blockDiagClear68_det_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    (z0 z1 w0 w1 : QRing R) (h0 : z0 * w0 = 1) (h1 : z1 * w1 = 1) :
    (blockDiagClear68 z0 z1).det ≠ 0 := by
  intro hd
  have hmul : (blockDiagClear68 z0 z1 * blockDiagClear68 w0 w1).det = 1 := by
    rw [blockDiagClear68_mul_self, h0, h1, blockDiagClear68_one, Matrix.det_one]
  rw [Matrix.det_mul, hd, zero_mul] at hmul
  exact zero_ne_one hmul

/-- Cleared circle weight polynomial for channel `s ∈ {2, 3}` multiplied by `(1 + t^2)^512`:
- `s = 2`: `(1 - t^2) * (1 + t^2) * clearedLinePolyGen (linePolyUniZ k) 255 t` (`qdeg ≤ 1024`)
- `s = 3`: `(1 - t^2) * (2 * t) * clearedLinePolyGen (linePolyUniZ k) 255 t` (`qdeg ≤ 1023 ≤ 1024`) -/
noncomputable def clearedCircleChannel {R : Type*} [CommRing R] (s k : ℕ) (t : R) : R :=
  (if s = 2 then (1 - t ^ 2) * (1 + t ^ 2) else (1 - t ^ 2) * (2 * t)) *
    clearedLinePolyGen (linePolyUniZ k) 255 t

private theorem clearedCircleChannel_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (s k : ℕ) (t : R) :
    φ (clearedCircleChannel s k t) = clearedCircleChannel s k (φ t) := by
  unfold clearedCircleChannel
  rw [map_mul, clearedLinePolyGen_map]
  split_ifs <;> simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat]

private theorem qdeg_clearedCircleChannel {R σ : Type*} [CommRing R]
    (s k : ℕ) (t : QRing (MvPolynomial σ R)) (ht : qdeg t ≤ 1) :
    qdeg (clearedCircleChannel s k t) ≤ 1024 := by
  unfold clearedCircleChannel
  have ht2 : qdeg (t ^ 2) ≤ 2 := (qdeg_pow_le t 2).trans (by omega)
  have h1m : qdeg (1 - t ^ 2) ≤ 2 := (qdeg_sub_le _ _).trans (max_le (by simp [qdeg_one]) ht2)
  have h1p : qdeg (1 + t ^ 2) ≤ 2 := (qdeg_add_le _ _).trans (max_le (by simp [qdeg_one]) ht2)
  have h2t : qdeg (2 * t) ≤ 1 := by
    have h2 : qdeg (2 : QRing (MvPolynomial σ R)) ≤ 0 := by
      have : (2 : QRing (MvPolynomial σ R)) = (1 : QRing _) + 1 := by ring
      rw [this]; exact (qdeg_add_le _ _).trans (by simp [qdeg_one])
    exact (qdeg_mul_le _ _).trans (by omega)
  have hfac : qdeg (if s = 2 then (1 - t ^ 2) * (1 + t ^ 2) else (1 - t ^ 2) * (2 * t)) ≤ 4 := by
    split_ifs
    · exact (qdeg_mul_le _ _).trans (by omega)
    · exact (qdeg_mul_le _ _).trans (by omega)
  have hcl := qdeg_clearedLinePolyGen (linePolyUniZ k) 255 t ht
  exact (qdeg_mul_le _ _).trans (by omega)

private theorem clearedCircleChannel_eval_qm31 (s k : ℕ) (hk : k ≤ 255) (t : QM31)
    (ht : 1 + t ^ 2 ≠ 0) :
    clearedCircleChannel s k t =
      (1 + t ^ 2) ^ 512 *
        ((if s = 2 then (1 - t ^ 2) / (1 + t ^ 2)
          else ((1 - t ^ 2) / (1 + t ^ 2)) * ((2 * t) / (1 + t ^ 2))) *
          PTOP.ProtocolRecords.lineBasis k (2 * ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 - 1)) := by
  unfold clearedCircleChannel
  have hdeg : (linePolyUniZ k).natDegree ≤ 255 := (linePolyUniZ_natDegree_le k).trans hk
  rw [clearedLinePolyGen_eval_field _ 255 hdeg t ht, linePolyUniZ_eval_qm31]
  have h512 : (1 + t ^ 2) ^ 512 = (1 + t ^ 2) ^ 2 * (1 + t ^ 2) ^ (2 * 255) := by
    rw [← pow_add]
  rw [h512]
  split_ifs
  · field_simp [ht]
  · field_simp [ht]

noncomputable def traceB23WeightQPoly (kind : Fin 6) (j : Fin 68) : ChalQPoly :=
  let k := traceB23K j.val
  let r := traceB23Row j.val
  let s := traceB23S j.val
  match kind.val with
  | 0 => qEqPoly r qAlpha - qEqPoly 1023 qAlpha
  | 1 => qEqPoly r qSuccPoint - qEqPoly 1023 qSuccPoint
  | 2 => qEqPoly r qXor12Point - qEqPoly 1023 qXor12Point
  | 3 => qExtraPoly (4 * k + s) - qExtraPoly 1023
  | 4 => clearedCircleChannel s k qT0 - clearedCircleChannel 3 255 qT0
  | _ => clearedCircleChannel s k qT1 - clearedCircleChannel 3 255 qT1

noncomputable def traceB23Poly :
    Matrix (Fin 68) (Fin 68) (MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)) :=
  Matrix.of fun i j =>
    if h1 : i.val < 24 then
      MvPolynomial.C ((traceB23WeightQPoly ⟨i.val / 4, by omega⟩ j).limb ⟨i.val % 4, by omega⟩)
    else if h2 : i.val < 46 then
      let q : Fin 22 := ⟨i.val - 24, by omega⟩
      if traceB23S j.val = 2 then linePolyMv (traceB23K j.val) (MvPolynomial.X q) else 0
    else
      let q : Fin 22 := ⟨i.val - 46, by omega⟩
      (if traceB23S j.val = 3 then linePolyMv (traceB23K j.val) (MvPolynomial.X q) else 0) -
        linePolyMv 255 (MvPolynomial.X q)

theorem traceB23Poly_totalDegree : traceB23Poly.det.totalDegree ≤ 8411 := by
  let colDeg2 : Fin 23 → ℕ := fun j => traceB23K j.val
  have hmin : ∀ j : Fin 23, 7 ≤ colDeg2 j := by decide
  have hsum : ((∑ j : Fin 23, colDeg2 j) - 7) + 22 * 255 = 8411 := by decide
  rw [← hsum]
  refine det_totalDegree_le_b23 traceB23Poly colDeg2 7 hmin ?_ ?_ ?_ ?_
  · intro i j hi
    simp only [traceB23Poly, Matrix.of_apply, dite_eq_left hi, MvPolynomial.totalDegree_C]
  · intro i j hi1 hi2 hj
    have hns2 : traceB23S j.val ≠ 2 := by
      have hm := allRangeAuxG_mem 8 0 68 _ (by decide) traceB23_meta_ok j.val (Nat.zero_le _) j.isLt
      simp only [decide_eq_true_eq] at hm
      intro hs2; have := hm.2.2.2.1 hs2; omega
    simp only [traceB23Poly, Matrix.of_apply, dite_eq_right (show ¬ i.val < 24 by omega),
      dite_eq_left hi2, ite_eq_right hns2]
  · intro i j hj hi1 hi2
    simp only [traceB23Poly, Matrix.of_apply, dite_eq_right (show ¬ i.val < 24 by omega),
      dite_eq_left hi2]
    split_ifs
    · have hx : (MvPolynomial.X (⟨i.val - 24, by omega⟩ : Fin 22) :
          MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)).totalDegree ≤ 1 := by
        rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
      exact (linePolyMv_totalDegree_le_t _ _).trans (by simpa [colDeg2] using Nat.mul_le_mul_left _ hx)
    · simp
  · intro i j hi
    simp only [traceB23Poly, Matrix.of_apply, dite_eq_right (show ¬ i.val < 24 by omega),
      dite_eq_right (show ¬ i.val < 46 by omega)]
    have hx : (MvPolynomial.X (⟨i.val - 46, by omega⟩ : Fin 22) :
        MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)).totalDegree ≤ 1 := by
      rw [MvPolynomial.X]; exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
    have h255 : (linePolyMv 255 (MvPolynomial.X (⟨i.val - 46, by omega⟩ : Fin 22) :
        MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31))).totalDegree ≤ 255 :=
      (linePolyMv_totalDegree_le_t _ _).trans (by simpa using Nat.mul_le_mul_left 255 hx)
    have hk255 : traceB23K j.val ≤ 255 := by
      have hm := allRangeAuxG_mem 8 0 68 _ (by decide) traceB23_meta_ok j.val (Nat.zero_le _) j.isLt
      simp only [decide_eq_true_eq] at hm; exact hm.2.2.2.2.2
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ h255)
    split_ifs
    · exact (linePolyMv_totalDegree_le_t _ _).trans
        (by calc traceB23K j.val * _ ≤ traceB23K j.val * 1 := Nat.mul_le_mul_left _ hx
              _ = traceB23K j.val := mul_one _
              _ ≤ 255 := hk255)
    · simp

theorem traceB23Poly_coeffDeg : coeffDeg traceB23Poly.det ≤ 8600 := by
  let rowDeg : Fin 68 → ℕ := fun i =>
    if i.val < 4 then 10
    else if i.val < 8 then 55
    else if i.val < 12 then 10
    else if i.val < 16 then 27
    else if i.val < 20 then 1024
    else if i.val < 24 then 1024
    else 0
  have hsum : (∑ i : Fin 68, rowDeg i) = 8600 := by decide
  rw [← hsum]
  refine det_coeffDeg_le_rows traceB23Poly rowDeg fun i j => ?_
  by_cases hi24 : i.val < 24
  · simp only [traceB23Poly, Matrix.of_apply, dite_eq_left hi24]
    refine (coeffDeg_C _).trans ((qdeg_limb_le_t _ _).trans ?_)
    unfold traceB23WeightQPoly
    have hk6 : i.val / 4 = 0 ∨ i.val / 4 = 1 ∨ i.val / 4 = 2 ∨ i.val / 4 = 3 ∨
        i.val / 4 = 4 ∨ i.val / 4 = 5 := by omega
    rcases hk6 with hk | hk | hk | hk | hk | hk
    · simp only [hk, rowDeg, show i.val < 4 by omega, ↓reduceIte]
      have h10 : ∑ _i : Fin 10, (1 : ℕ) = 10 := by decide
      rw [← h10]
      exact (qdeg_sub_le _ _).trans (max_le
        (qdeg_qEqPoly _ qAlpha (fun _ => 1) fun c => qdeg_qVar _)
        (qdeg_qEqPoly _ qAlpha (fun _ => 1) fun c => qdeg_qVar _))
    · simp only [hk, rowDeg, show ¬ i.val < 4 by omega, show i.val < 8 by omega, ↓reduceIte]
      have h55 : ∑ c : Fin 10, (10 - c.val) = 55 := by decide
      rw [← h55]
      exact (qdeg_sub_le _ _).trans (max_le
        (qdeg_qEqPoly _ qSuccPoint (fun c => 10 - c.val) qdeg_qSuccPoint)
        (qdeg_qEqPoly _ qSuccPoint (fun c => 10 - c.val) qdeg_qSuccPoint))
    · simp only [hk, rowDeg, show ¬ i.val < 4 by omega, show ¬ i.val < 8 by omega,
        show i.val < 12 by omega, ↓reduceIte]
      have h10 : ∑ _i : Fin 10, (1 : ℕ) = 10 := by decide
      rw [← h10]
      exact (qdeg_sub_le _ _).trans (max_le
        (qdeg_qEqPoly _ qXor12Point (fun _ => 1) qdeg_qXor12Point)
        (qdeg_qEqPoly _ qXor12Point (fun _ => 1) qdeg_qXor12Point))
    · simp only [hk, rowDeg, show ¬ i.val < 4 by omega, show ¬ i.val < 8 by omega,
        show ¬ i.val < 12 by omega, show i.val < 16 by omega, ↓reduceIte]
      exact (qdeg_sub_le _ _).trans (max_le (qdeg_qExtraPoly _) (qdeg_qExtraPoly _))
    · simp only [hk, rowDeg, show ¬ i.val < 4 by omega, show ¬ i.val < 8 by omega,
        show ¬ i.val < 12 by omega, show ¬ i.val < 16 by omega,
        show i.val < 20 by omega, ↓reduceIte]
      exact (qdeg_sub_le _ _).trans (max_le
        (qdeg_clearedCircleChannel _ _ qT0 (qdeg_qVar _))
        (qdeg_clearedCircleChannel _ _ qT0 (qdeg_qVar _)))
    · simp only [hk, rowDeg, show ¬ i.val < 4 by omega, show ¬ i.val < 8 by omega,
        show ¬ i.val < 12 by omega, show ¬ i.val < 16 by omega,
        show ¬ i.val < 20 by omega, hi24, ↓reduceIte]
      exact (qdeg_sub_le _ _).trans (max_le
        (qdeg_clearedCircleChannel _ _ qT1 (qdeg_qVar _))
        (qdeg_clearedCircleChannel _ _ qT1 (qdeg_qVar _)))
  · have hr0 : rowDeg i = 0 := by
      simp [rowDeg, show ¬ i.val < 4 by omega, show ¬ i.val < 8 by omega,
        show ¬ i.val < 12 by omega, show ¬ i.val < 16 by omega,
        show ¬ i.val < 20 by omega, hi24]
    rw [hr0]
    simp only [traceB23Poly, Matrix.of_apply, dite_eq_right hi24]
    have hlp0 : ∀ (n : ℕ) (q : Fin 22),
        coeffDeg (linePolyMv n (MvPolynomial.X q :
          MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31))) ≤ 0 := by
      intro n q
      have h1 : ∀ (k : ℕ) (p : MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)),
          coeffDeg p ≤ 0 → coeffDeg (linePolyMv k p) ≤ 0 := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro p hp
          rw [linePolyMv]
          by_cases hk : k = 0
          · rw [dite_eq_left hk]; exact coeffDeg_one_t
          · rw [dite_eq_right hk]
            have hpp : coeffDeg (2 * p * p - 1) ≤ 0 := by
              refine (coeffDeg_sub _ _).trans (max_le ?_ coeffDeg_one_t)
              have h2 : coeffDeg (2 : MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)) ≤ 0 := by
                have : (2 : MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)) = 1 + 1 := by ring
                rw [this]; exact (coeffDeg_add _ _).trans (max_le coeffDeg_one_t coeffDeg_one_t)
              exact (coeffDeg_mul _ _).trans (by
                have h2p := (coeffDeg_mul _ _).trans (Nat.add_le_add h2 hp)
                omega)
            have ih' := ih (k / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide)) _ hpp
            refine (coeffDeg_mul _ _).trans ?_
            split_ifs
            · exact (Nat.add_le_add coeffDeg_one_t ih')
            · exact (Nat.add_le_add hp ih')
      exact h1 n _ (coeffDeg_X_t q)
    by_cases hi46 : i.val < 46
    · rw [dite_eq_left hi46]
      split_ifs
      · exact hlp0 _ _
      · simp [coeffDeg_zero_t]
    · rw [dite_eq_right hi46]
      refine (coeffDeg_sub _ _).trans (max_le ?_ (hlp0 _ _))
      split_ifs
      · exact hlp0 _ _
      · simp [coeffDeg_zero_t]

/-! ## 6. Evaluation identity `traceB23Poly_eval_det` (split into small helpers) -/

private theorem evalTwo_linePolyMv_t (v : Fin 22 → M31) (y : Fin 48 → M31) (m : ℕ) (q : Fin 22) :
    evalTwo v y (linePolyMv m (MvPolynomial.X q)) = PTOP.ProtocolRecords.lineBasis m (v q) := by
  have h1 : ∀ (k : ℕ) (p : MvPolynomial (Fin 22) (MvPolynomial (Fin 48) M31)),
      evalTwo v y (linePolyMv k p) = PTOP.ProtocolRecords.lineBasis k (evalTwo v y p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro p
      conv_lhs => rw [linePolyMv]
      conv_rhs => rw [PTOP.ProtocolRecords.lineBasis]
      by_cases hk : k = 0
      · simp [hk, evalTwo]
      · rw [dite_eq_right hk, ite_eq_right hk]
        change evalTwoHomT v y _ = _
        rw [map_mul, evalTwoHomT_apply, evalTwoHomT_apply,
            ih (k / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide))]
        have harg : evalTwo v y (2 * p * p - 1) = 2 * evalTwo v y p * evalTwo v y p - 1 := by
          rw [← evalTwoHomT_apply, map_sub, map_mul, map_mul, map_ofNat, map_one, evalTwoHomT_apply]
        rw [harg]
        by_cases hm : k % 2 = 0
        · simp only [hm, ↓reduceIte, ← evalTwoHomT_apply, map_one, one_mul]
        · simp only [hm, ↓reduceIte]
  rw [h1]
  have hx : evalTwo v y (MvPolynomial.X q) = v q := by
    unfold evalTwo; simp [MvPolynomial.map_X, MvPolynomial.eval_X]
  rw [hx]

private theorem traceB23Poly_eval_lt16 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (i j : Fin 68) (hi16 : i.val < 16) :
    evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec48Of x) (traceB23Poly i j) =
      traceB23Mat fallback x i j := by
  have hi24 : i.val < 24 := by omega
  have hm := allRangeAuxG_mem 8 0 68 _ (by decide) traceB23_meta_ok j.val (Nat.zero_le _) j.isLt
  simp only [decide_eq_true_eq] at hm
  have hrow_eq : (traceColRow (Sum.inl j)).val = traceB23Row j.val := rfl
  simp only [traceB23Poly, Matrix.of_apply, dite_eq_left hi24]
  change evalTwo _ _ (MvPolynomial.C _) = _
  rw [evalTwoT_C, ← limb_qEvalM]
  simp only [traceB23Mat, Matrix.of_apply, dite_eq_left hi24]
  congr 1
  unfold traceB23WeightQPoly
  have hk4 : i.val / 4 = 0 ∨ i.val / 4 = 1 ∨ i.val / 4 = 2 ∨ i.val / 4 = 3 := by omega
  rcases hk4 with hk | hk | hk | hk
  · have hkind : (⟨1 + i.val / 4, by omega⟩ : Fin 7) = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hkind, rawWeight_eval_1, rawWeight_eval_1, hrow_eq]
    simp [hk, map_sub]
  · have hkind : (⟨1 + i.val / 4, by omega⟩ : Fin 7) = ⟨2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hkind, rawWeight_eval_2, rawWeight_eval_2, hrow_eq]
    simp [hk, map_sub]
  · have hkind : (⟨1 + i.val / 4, by omega⟩ : Fin 7) = ⟨3, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hkind, rawWeight_eval_3, rawWeight_eval_3, hrow_eq]
    simp [hk, map_sub]
  · have hkind : (⟨1 + i.val / 4, by omega⟩ : Fin 7) = ⟨4, by omega⟩ := Fin.ext (by dsimp; omega)
    have h4r := rawWeight_eval_4 fallback x ⟨4 * traceB23K j.val + traceB23S j.val, hm.1⟩
      (traceColRow (Sum.inl j)) hm.2.1
    have h4p := rawWeight_eval_4 fallback x ⟨1023, by omega⟩ 1023 tau_1023
    rw [hkind, h4r, h4p]
    simp [hk, map_sub]

private theorem issuedOf_zxy_param (fallback : QM31 × QM31) (x : AttemptChallenge)
    (p : Fin 2) (tp : QM31) (htp : 1 + tp ^ 2 ≠ 0)
    (hp : (if p = 0 then x.t0 else x.t1) = tp) :
    (issuedOf fallback x).zx p = (1 - tp ^ 2) / (1 + tp ^ 2) ∧
      (issuedOf fallback x).zy p = (2 * tp) / (1 + tp ^ 2) := by
  rw [issuedOf_zx fallback x p, issuedOf_zy fallback x p]
  by_cases hp0 : p = 0
  · rw [ite_eq_left hp0] at hp
    rw [ite_eq_left hp0, ite_eq_left hp0, hp]
    unfold circleOf
    simp only [htp, ↓reduceIte, and_self]
  · rw [ite_eq_right hp0] at hp
    rw [ite_eq_right hp0, ite_eq_right hp0, hp]
    unfold circleOf
    simp only [htp, ↓reduceIte, and_self]

private theorem traceB23Poly_eval_circle (fallback : QM31 × QM31) (x : AttemptChallenge)
    (p : Fin 2) (tp : QM31) (htp : 1 + tp ^ 2 ≠ 0)
    (hzx : (issuedOf fallback x).zx p = (1 - tp ^ 2) / (1 + tp ^ 2))
    (hzy : (issuedOf fallback x).zy p = (2 * tp) / (1 + tp ^ 2))
    (j : Fin 68) :
    clearedCircleChannel (traceB23S j.val) (traceB23K j.val) tp -
      clearedCircleChannel 3 255 tp =
      (1 + tp ^ 2) ^ 512 *
        (rawWeight (issuedOf fallback x) ⟨5 + p.val, by omega⟩ (traceColRow (Sum.inl j)) -
          rawWeight (issuedOf fallback x) ⟨5 + p.val, by omega⟩ 1023) := by
  have hm := allRangeAuxG_mem 8 0 68 _ (by decide) traceB23_meta_ok j.val (Nat.zero_le _) j.isLt
  simp only [decide_eq_true_eq] at hm
  rw [clearedCircleChannel_eval_qm31 _ _ hm.2.2.2.2.2 tp htp,
      clearedCircleChannel_eval_qm31 3 255 le_rfl tp htp, ← mul_sub]
  apply congrArg ((1 + tp ^ 2) ^ 512 * ·)
  have hrw := rawWeight_eval_circle fallback x p ⟨4 * traceB23K j.val + traceB23S j.val, hm.1⟩
    (traceColRow (Sum.inl j)) hm.2.1
  have hrwp := rawWeight_eval_circle fallback x p ⟨1023, by omega⟩ 1023 tau_1023
  have h2u : 2 * ((1 - tp ^ 2) / (1 + tp ^ 2)) ^ 2 - 1 =
      2 * (issuedOf fallback x).zx p * (issuedOf fallback x).zx p - 1 := by
    rw [hzx]; ring
  rw [h2u, hrw, hrwp, hzx, hzy]
  have hs_lt : traceB23S j.val < 4 := by rcases hm.2.2.1 with h | h <;> omega
  have hdiv : (4 * traceB23K j.val + traceB23S j.val) / 4 = traceB23K j.val := by omega
  have hmod : (4 * traceB23K j.val + traceB23S j.val) % 4 = traceB23S j.val := by omega
  simp only [hdiv, hmod, show (1023 : ℕ) / 4 = 255 from rfl, show (1023 : ℕ) % 4 = 3 from rfl,
    show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
  rcases hm.2.2.1 with hs2 | hs3
  · simp [hs2]
  · simp [hs3]

private theorem traceB23Poly_eval_16_19 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 ^ 2 ≠ 0) (D0 D1 : QM31) (hD0 : D0 = (1 + x.t0 ^ 2) ^ 512)
    (i j : Fin 68) (hi16 : ¬ i.val < 16) (hi20 : i.val < 20) :
    evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec48Of x) (traceB23Poly i j) =
      (blockDiagClear68 (qm31Equiv.symm D0) (qm31Equiv.symm D1) * traceB23Mat fallback x) i j := by
  have hi24 : i.val < 24 := by omega
  have hi_eq : i = ⟨16 + (i.val - 16), by omega⟩ := Fin.ext (by dsimp; omega)
  conv_rhs => rw [hi_eq]
  rw [blockDiagClear68_mul_16_19 _ _ _ ⟨i.val - 16, by omega⟩ j]
  have hvec : (fun t : Fin 4 => traceB23Mat fallback x ⟨16 + t.val, by omega⟩ j) =
      limb (rawWeight (issuedOf fallback x) ⟨5, by omega⟩ (traceColRow (Sum.inl j)) -
        rawWeight (issuedOf fallback x) ⟨5, by omega⟩ 1023) := by
    funext t
    simp only [traceB23Mat, Matrix.of_apply, dite_eq_left (show 16 + t.val < 24 by omega)]
    have hk : (⟨1 + (16 + t.val) / 4, by omega⟩ : Fin 7) = ⟨5, by omega⟩ := Fin.ext (by dsimp; omega)
    have hl : (⟨(16 + t.val) % 4, by omega⟩ : Fin 4) = t := Fin.ext (by dsimp; omega)
    rw [hk, hl]
  rw [hvec, mulMat4_qm31_mulVec]
  simp only [traceB23Poly, Matrix.of_apply, dite_eq_left hi24]
  change evalTwo _ _ (MvPolynomial.C _) = _
  rw [evalTwoT_C, ← limb_qEvalM]
  have hl_eq : (⟨i.val % 4, by omega⟩ : Fin 4) = ⟨i.val - 16, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hl_eq]
  apply congrArg (fun z => limb z ⟨i.val - 16, by omega⟩)
  have hk_eq : i.val / 4 = 4 := by omega
  unfold traceB23WeightQPoly
  simp only [hk_eq, map_sub]
  rw [clearedCircleChannel_map, clearedCircleChannel_map, qEvalM_qT0_of_x, hD0]
  have hz := issuedOf_zxy_param fallback x 0 x.t0 ht0 rfl
  exact traceB23Poly_eval_circle fallback x 0 x.t0 ht0 hz.1 hz.2 j

private theorem traceB23Poly_eval_20_23 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht1 : 1 + x.t1 ^ 2 ≠ 0) (D0 D1 : QM31) (hD1 : D1 = (1 + x.t1 ^ 2) ^ 512)
    (i j : Fin 68) (hi20 : ¬ i.val < 20) (hi24 : i.val < 24) :
    evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec48Of x) (traceB23Poly i j) =
      (blockDiagClear68 (qm31Equiv.symm D0) (qm31Equiv.symm D1) * traceB23Mat fallback x) i j := by
  have hi_eq : i = ⟨20 + (i.val - 20), by omega⟩ := Fin.ext (by dsimp; omega)
  conv_rhs => rw [hi_eq]
  rw [blockDiagClear68_mul_20_23 _ _ _ ⟨i.val - 20, by omega⟩ j]
  have hvec : (fun t : Fin 4 => traceB23Mat fallback x ⟨20 + t.val, by omega⟩ j) =
      limb (rawWeight (issuedOf fallback x) ⟨6, by omega⟩ (traceColRow (Sum.inl j)) -
        rawWeight (issuedOf fallback x) ⟨6, by omega⟩ 1023) := by
    funext t
    simp only [traceB23Mat, Matrix.of_apply, dite_eq_left (show 20 + t.val < 24 by omega)]
    have hk : (⟨1 + (20 + t.val) / 4, by omega⟩ : Fin 7) = ⟨6, by omega⟩ := Fin.ext (by dsimp; omega)
    have hl : (⟨(20 + t.val) % 4, by omega⟩ : Fin 4) = t := Fin.ext (by dsimp; omega)
    rw [hk, hl]
  rw [hvec, mulMat4_qm31_mulVec]
  simp only [traceB23Poly, Matrix.of_apply, dite_eq_left hi24]
  change evalTwo _ _ (MvPolynomial.C _) = _
  rw [evalTwoT_C, ← limb_qEvalM]
  have hl_eq : (⟨i.val % 4, by omega⟩ : Fin 4) = ⟨i.val - 20, by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hl_eq]
  apply congrArg (fun z => limb z ⟨i.val - 20, by omega⟩)
  have hk_eq : i.val / 4 = 5 := by omega
  unfold traceB23WeightQPoly
  simp only [hk_eq, map_sub]
  rw [clearedCircleChannel_map, clearedCircleChannel_map, qEvalM_qT1_of_x, hD1]
  have hz := issuedOf_zxy_param fallback x 1 x.t1 ht1 rfl
  exact traceB23Poly_eval_circle fallback x 1 x.t1 ht1 hz.1 hz.2 j

private theorem traceB23Poly_eval_ge24 (fallback : QM31 × QM31) (x : AttemptChallenge)
    (D0 D1 : QM31) (i j : Fin 68) (hi24 : ¬ i.val < 24) :
    evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec48Of x) (traceB23Poly i j) =
      (blockDiagClear68 (qm31Equiv.symm D0) (qm31Equiv.symm D1) * traceB23Mat fallback x) i j := by
  rw [blockDiagClear68_mul_ge24 _ _ _ _ _ (by omega)]
  simp only [traceB23Poly, traceB23Mat, Matrix.of_apply, dite_eq_right hi24]
  by_cases hi46 : i.val < 46
  · rw [dite_eq_left hi46, dite_eq_left hi46]
    split_ifs
    · exact evalTwo_linePolyMv_t _ _ _ _
    · rw [← evalTwoHomT_apply, map_zero]
  · rw [dite_eq_right hi46, dite_eq_right hi46]
    rw [← evalTwoHomT_apply, map_sub, evalTwoHomT_apply, evalTwoHomT_apply,
        evalTwo_linePolyMv_t _ _ 255]
    congr 1
    split_ifs
    · exact evalTwo_linePolyMv_t _ _ _ _
    · rw [← evalTwoHomT_apply, map_zero]

theorem traceB23Poly_eval_det (fallback : QM31 × QM31) (x : AttemptChallenge)
    (ht0 : 1 + x.t0 ^ 2 ≠ 0) (ht1 : 1 + x.t1 ^ 2 ≠ 0) :
    evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec48Of x) traceB23Poly.det =
      (blockDiagClear68
        (qm31Equiv.symm ((1 + x.t0 ^ 2) ^ 512))
        (qm31Equiv.symm ((1 + x.t1 ^ 2) ^ 512))).det *
      (traceB23Mat fallback x).det := by
  set v := fun q : Fin 22 => nativeLineNode (x.queries q).val
  set y := limbVec48Of x
  set D0 : QM31 := (1 + x.t0 ^ 2) ^ 512
  set D1 : QM31 := (1 + x.t1 ^ 2) ^ 512
  set L := blockDiagClear68 (qm31Equiv.symm D0) (qm31Equiv.symm D1)
  have hmat : traceB23Poly.map (evalTwoHomT v y) = L * traceB23Mat fallback x := by
    ext i j
    rw [Matrix.map_apply, evalTwoHomT_apply]
    by_cases hi16 : i.val < 16
    · rw [blockDiagClear68_mul_lt16 _ _ _ _ _ hi16]
      exact traceB23Poly_eval_lt16 fallback x i j hi16
    · by_cases hi20 : i.val < 20
      · exact traceB23Poly_eval_16_19 fallback x ht0 D0 D1 rfl i j hi16 hi20
      · by_cases hi24 : i.val < 24
        · exact traceB23Poly_eval_20_23 fallback x ht1 D0 D1 rfl i j hi20 hi24
        · exact traceB23Poly_eval_ge24 fallback x D0 D1 i j hi24
  rw [← Matrix.det_mul, ← hmat, ← evalTwoHomT_apply, ← map_det_eq (evalTwoHomT v y) traceB23Poly]

/-! ## 7. Witness nonvanishing of `traceB23Poly.det` from `traceB23_ok_0..16` -/

private def witY48T : Fin 48 → M31 :=
  chal12To48Equiv fun k =>
    if _ : k.val < 10 then qNatToQM31 (TraceCert.witAlphaNat k.val)
    else if k.val = 10 then qNatToQM31 TraceCert.witT0Nat
    else qNatToQM31 TraceCert.witT1Nat

private def witV22T : Fin 22 → M31 := fun q => ((2 + q.val : ℕ) : M31)

private theorem qNatToQM31_nat_t (n : ℕ) : qNatToQM31 (n, 0, 0, 0) = (n : QM31) := by
  have hq : ∀ k : ℕ, (k : QRing M31) = ⟨(k : M31), 0, 0, 0⟩ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.cast_succ, ih]
      apply QRing.ext <;> simp [Nat.cast_succ] <;> rfl
  rw [← map_natCast qm31Equiv n, hq n]
  rfl

private theorem tAddNat_cast (x y : QNat4) :
    qNatToQM31 (TraceCert.qAddNat x y) = qNatToQM31 x + qNatToQM31 y := qNat_add_cast x y
private theorem tSubNat_cast (x y : QNat4) :
    qNatToQM31 (TraceCert.qSubNat x y) = qNatToQM31 x - qNatToQM31 y := qNat_sub_cast x y
private theorem tMulNat_cast (x y : QNat4) :
    qNatToQM31 (TraceCert.qMulNat x y) = qNatToQM31 x * qNatToQM31 y := qNat_mul_cast x y
private theorem tPowNat_cast (x : QNat4) : ∀ n : ℕ,
    qNatToQM31 (TraceCert.qPowNat x n) = qNatToQM31 x ^ n
  | 0 => by simp [TraceCert.qPowNat, TraceCert.qOneNat, qNatToQM31]
  | n + 1 => by
    rw [TraceCert.qPowNat, pow_succ, ← tPowNat_cast x n]
    exact tMulNat_cast _ _

private theorem tLineBasisNat_cast (n : ℕ) (x : QNat4) (hn : n < 1024) :
    qNatToQM31 (TraceCert.qLineBasisNat n x) = PTOP.ProtocolRecords.lineBasis n (qNatToQM31 x) := by
  have haux : ∀ (fuel k : ℕ) (y : QNat4), k < 2 ^ fuel →
      qNatToQM31 (TraceCert.qLineBasisNatAux fuel k y) = PTOP.ProtocolRecords.lineBasis k (qNatToQM31 y) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k y hk
      have hk0 : k = 0 := by omega
      subst hk0
      unfold TraceCert.qLineBasisNatAux TraceCert.qOneNat qNatToQM31 PTOP.ProtocolRecords.lineBasis
      simp
    | succ f ih =>
      intro k y hk
      rw [TraceCert.qLineBasisNatAux, PTOP.ProtocolRecords.lineBasis]
      by_cases hk0 : k = 0
      · subst hk0; unfold TraceCert.qOneNat qNatToQM31; simp
      · simp only [hk0, ↓reduceIte]
        have hlt : k / 2 < 2 ^ f := by
          have : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
          omega
        rw [tMulNat_cast, ih (k / 2) _ hlt, tSubNat_cast, tMulNat_cast, tMulNat_cast]
        have h2 : qNatToQM31 (2, 0, 0, 0) = (2 : QM31) := by simpa using qNatToQM31_nat_t 2
        have h1 : qNatToQM31 TraceCert.qOneNat = (1 : QM31) := rfl
        rw [h2, h1, show (2 : QM31) * (qNatToQM31 y * qNatToQM31 y) - 1 =
            2 * qNatToQM31 y * qNatToQM31 y - 1 by ring]
        by_cases hev : k % 2 = 0
        · simp [hev, h1]
        · simp [hev]
  exact haux 11 n x (by omega)

private theorem qEvalM_witT_qAlpha (i : Fin 10) :
    qEvalM witY48T (qAlpha i) = qNatToQM31 (TraceCert.witAlphaNat i.val) := by
  unfold qAlpha witY48T
  rw [qEvalM_qVar, chal12To48Equiv.symm_apply_apply]
  simp [i.isLt]

private theorem qEvalM_witT_qT0 : qEvalM witY48T qT0 = qNatToQM31 TraceCert.witT0Nat := by
  unfold qT0 witY48T; rw [qEvalM_qVar, chal12To48Equiv.symm_apply_apply]; simp

private theorem qEvalM_witT_qT1 : qEvalM witY48T qT1 = qNatToQM31 TraceCert.witT1Nat := by
  unfold qT1 witY48T; rw [qEvalM_qVar, chal12To48Equiv.symm_apply_apply]; simp

private theorem tSuccCarryNat_wit_cast : ∀ k : ℕ, k ≤ 10 →
    qNatToQM31 (TraceCert.qSuccCarryNat k) = qEvalM witY48T (qSuccCarry k)
  | 0, _ => by simp [TraceCert.qSuccCarryNat, qSuccCarry, TraceCert.qOneNat, qNatToQM31]
  | k + 1, hk => by
    simp only [TraceCert.qSuccCarryNat, qSuccCarry, show k < 10 by omega, ↓reduceDIte, map_mul]
    rw [tMulNat_cast, tSuccCarryNat_wit_cast k (by omega), qEvalM_witT_qAlpha]

private theorem allRange_eq_G (fuel lo hi : ℕ) (p : ℕ → Bool) :
    TraceCert.allRangeAux fuel lo hi p = allRangeAuxG fuel lo hi p := by
  induction fuel generalizing lo hi with
  | zero => rfl
  | succ f ih =>
    unfold TraceCert.allRangeAux allRangeAuxG
    split_ifs <;> simp [ih]

private theorem tSuccPointNat_wit_cast (c : Fin 10) :
    qNatToQM31 (TraceCert.qSuccPointFast c.val) = qEvalM witY48T (qSuccPoint c) := by
  have hfast : TraceCert.qSuccPointFast c.val = TraceCert.qSuccPointNat c.val := by
    have hok := TraceCert.qSuccPointFast_ok
    rw [TraceCert.allRange, allRange_eq_G] at hok
    exact beq_iff_eq.mp (allRangeAuxG_mem 8 0 10 _ (by decide) hok c.val (Nat.zero_le _) c.isLt)
  rw [hfast]
  unfold TraceCert.qSuccPointNat qSuccPoint
  dsimp only
  simp only [map_sub, map_add, map_mul]
  rw [tSubNat_cast, tAddNat_cast, tAddNat_cast, tMulNat_cast,
      tSuccCarryNat_wit_cast (9 - c.val) (by omega), qEvalM_witT_qAlpha]

private theorem tXor12PointNat_wit_cast (c : Fin 10) :
    qNatToQM31 (TraceCert.qXor12PointNat c.val) = qEvalM witY48T (qXor12Point c) := by
  unfold TraceCert.qXor12PointNat qXor12Point
  split_ifs
  · rw [tSubNat_cast, map_sub, map_one, qEvalM_witT_qAlpha]; rfl
  · exact (qEvalM_witT_qAlpha c).symm

private theorem tEqNat_wit_cast (row : ℕ) (ptsN : ℕ → QNat4) (ptsQ : Fin 10 → ChalQPoly)
    (hpts : ∀ c : Fin 10, qNatToQM31 (ptsN c.val) = qEvalM witY48T (ptsQ c)) :
    qNatToQM31 (TraceCert.qEqNat row ptsN) = qEvalM witY48T (qEqPoly row ptsQ) := by
  unfold TraceCert.qEqNat qEqPoly
  rw [map_prod]
  have haux : ∀ (n : ℕ) (hn : n ≤ 10) (acc : QNat4),
      qNatToQM31 (TraceCert.qEqNatAux row ptsN n acc) =
        qNatToQM31 acc * ∏ i : Fin n,
          (if row.testBit i.val then qEvalM witY48T (ptsQ ⟨9 - i.val, by omega⟩)
           else 1 - qEvalM witY48T (ptsQ ⟨9 - i.val, by omega⟩)) := by
    intro n
    induction n with
    | zero => intro _ acc; simp [TraceCert.qEqNatAux]
    | succ k ih =>
      intro hk acc
      rw [TraceCert.qEqNatAux, ih (by omega), tMulNat_cast, Fin.prod_univ_castSucc]
      have hf : qNatToQM31 (if row.testBit k then ptsN (9 - k) else TraceCert.qSubNat TraceCert.qOneNat (ptsN (9 - k))) =
          if row.testBit k then qEvalM witY48T (ptsQ ⟨9 - k, by omega⟩)
          else 1 - qEvalM witY48T (ptsQ ⟨9 - k, by omega⟩) := by
        split_ifs
        · exact hpts ⟨9 - k, by omega⟩
        · rw [tSubNat_cast, hpts ⟨9 - k, by omega⟩]; rfl
      rw [hf]
      simp only [Fin.val_castSucc, Fin.val_last]
      ring
  rw [haux 10 le_rfl TraceCert.qOneNat]
  have h1q : qNatToQM31 TraceCert.qOneNat = 1 := rfl
  rw [h1q, one_mul]
  let rev10 : _root_.Equiv (Fin 10) (Fin 10) :=
    { toFun := fun i => ⟨9 - i.val, by omega⟩
      invFun := fun i => ⟨9 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp; omega)
      right_inv := fun i => Fin.ext (by dsimp; omega) }
  refine Fintype.prod_equiv rev10 _ _ fun i => ?_
  have hsub : 9 - (9 - i.val) = i.val := by omega
  simp only [rev10, Equiv.coe_fn_mk, hsub]
  split_ifs <;> simp

private theorem tExtraNat_wit_cast (d : ℕ) :
    qNatToQM31 (TraceCert.qExtraNat d) = qEvalM witY48T (qExtraPoly d) := by
  unfold TraceCert.qExtraNat qExtraPoly
  split_ifs
  · rw [tPowNat_cast, map_pow, qEvalM_witT_qAlpha]
  · rw [tPowNat_cast, map_pow, qEvalM_witT_qAlpha]
  · simp [TraceCert.qZeroNat, qNatToQM31]

private theorem qNatToQM31_ne_zero_of_fst_ne_t (x : QNat4)
    (hlt : x.1 < 2147483647) (hne : x.1 ≠ 0) : qNatToQM31 x ≠ 0 := by
  intro h0
  have hre : (x.1 : M31) = 0 := congrArg (fun z : QM31 => z.re.re) h0
  have hdvd : 2147483647 ∣ x.1 := (ZMod.natCast_eq_zero_iff x.1 2147483647).mp hre
  exact hne (Nat.eq_zero_of_dvd_of_lt hdvd hlt)

private theorem witT0T_den_ne_zero : (1 : QM31) + qNatToQM31 TraceCert.witT0Nat ^ 2 ≠ 0 := by
  have hcast : qNatToQM31 (TraceCert.qAddNat TraceCert.qOneNat
      (TraceCert.qMulNat TraceCert.witT0Nat TraceCert.witT0Nat)) =
      1 + qNatToQM31 TraceCert.witT0Nat ^ 2 := by
    rw [tAddNat_cast, tMulNat_cast, sq]; rfl
  rw [← hcast]
  exact qNatToQM31_ne_zero_of_fst_ne_t _ (by decide) (by decide)

private theorem witT1T_den_ne_zero : (1 : QM31) + qNatToQM31 TraceCert.witT1Nat ^ 2 ≠ 0 := by
  have hcast : qNatToQM31 (TraceCert.qAddNat TraceCert.qOneNat
      (TraceCert.qMulNat TraceCert.witT1Nat TraceCert.witT1Nat)) =
      1 + qNatToQM31 TraceCert.witT1Nat ^ 2 := by
    rw [tAddNat_cast, tMulNat_cast, sq]; rfl
  rw [← hcast]
  exact qNatToQM31_ne_zero_of_fst_ne_t _ (by decide) (by decide)

private theorem witXYU0_eq :
    qNatToQM31 TraceCert.witX0Nat = (1 - qNatToQM31 TraceCert.witT0Nat ^ 2) / (1 + qNatToQM31 TraceCert.witT0Nat ^ 2) ∧
    qNatToQM31 TraceCert.witY0Nat = (2 * qNatToQM31 TraceCert.witT0Nat) / (1 + qNatToQM31 TraceCert.witT0Nat ^ 2) ∧
    qNatToQM31 TraceCert.witU0Nat = 2 * ((1 - qNatToQM31 TraceCert.witT0Nat ^ 2) / (1 + qNatToQM31 TraceCert.witT0Nat ^ 2)) ^ 2 - 1 := by
  have h1 : qNatToQM31 TraceCert.qOneNat = (1 : QM31) := rfl
  have h2 : qNatToQM31 (2, 0, 0, 0) = (2 : QM31) := by simpa using qNatToQM31_nat_t 2
  have ht0 := witT0T_den_ne_zero
  have hx : qNatToQM31 TraceCert.witX0Nat =
      (1 - qNatToQM31 TraceCert.witT0Nat ^ 2) / (1 + qNatToQM31 TraceCert.witT0Nat ^ 2) := by
    have hr := congrArg qNatToQM31 TraceCert.witX0Nat_rel
    simp only [tMulNat_cast, tAddNat_cast, tSubNat_cast, h1] at hr
    exact eq_div_of_mul_eq ht0 (by linear_combination hr)
  have hy : qNatToQM31 TraceCert.witY0Nat =
      (2 * qNatToQM31 TraceCert.witT0Nat) / (1 + qNatToQM31 TraceCert.witT0Nat ^ 2) := by
    have hr := congrArg qNatToQM31 TraceCert.witY0Nat_rel
    simp only [tMulNat_cast, tAddNat_cast, h1, h2] at hr
    exact eq_div_of_mul_eq ht0 (by linear_combination hr)
  have hu : qNatToQM31 TraceCert.witU0Nat =
      2 * ((1 - qNatToQM31 TraceCert.witT0Nat ^ 2) / (1 + qNatToQM31 TraceCert.witT0Nat ^ 2)) ^ 2 - 1 := by
    have hr := congrArg qNatToQM31 TraceCert.witU0Nat_rel
    simp only [tMulNat_cast, tSubNat_cast, h1, h2] at hr
    rw [← hr, hx]; ring
  exact ⟨hx, hy, hu⟩

private theorem witXYU1_eq :
    qNatToQM31 TraceCert.witX1Nat = (1 - qNatToQM31 TraceCert.witT1Nat ^ 2) / (1 + qNatToQM31 TraceCert.witT1Nat ^ 2) ∧
    qNatToQM31 TraceCert.witY1Nat = (2 * qNatToQM31 TraceCert.witT1Nat) / (1 + qNatToQM31 TraceCert.witT1Nat ^ 2) ∧
    qNatToQM31 TraceCert.witU1Nat = 2 * ((1 - qNatToQM31 TraceCert.witT1Nat ^ 2) / (1 + qNatToQM31 TraceCert.witT1Nat ^ 2)) ^ 2 - 1 := by
  have h1 : qNatToQM31 TraceCert.qOneNat = (1 : QM31) := rfl
  have h2 : qNatToQM31 (2, 0, 0, 0) = (2 : QM31) := by simpa using qNatToQM31_nat_t 2
  have ht1 := witT1T_den_ne_zero
  have hx : qNatToQM31 TraceCert.witX1Nat =
      (1 - qNatToQM31 TraceCert.witT1Nat ^ 2) / (1 + qNatToQM31 TraceCert.witT1Nat ^ 2) := by
    have hr := congrArg qNatToQM31 TraceCert.witX1Nat_rel
    simp only [tMulNat_cast, tAddNat_cast, tSubNat_cast, h1] at hr
    exact eq_div_of_mul_eq ht1 (by linear_combination hr)
  have hy : qNatToQM31 TraceCert.witY1Nat =
      (2 * qNatToQM31 TraceCert.witT1Nat) / (1 + qNatToQM31 TraceCert.witT1Nat ^ 2) := by
    have hr := congrArg qNatToQM31 TraceCert.witY1Nat_rel
    simp only [tMulNat_cast, tAddNat_cast, h1, h2] at hr
    exact eq_div_of_mul_eq ht1 (by linear_combination hr)
  have hu : qNatToQM31 TraceCert.witU1Nat =
      2 * ((1 - qNatToQM31 TraceCert.witT1Nat ^ 2) / (1 + qNatToQM31 TraceCert.witT1Nat ^ 2)) ^ 2 - 1 := by
    have hr := congrArg qNatToQM31 TraceCert.witU1Nat_rel
    simp only [tMulNat_cast, tSubNat_cast, h1, h2] at hr
    rw [← hr, hx]; ring
  exact ⟨hx, hy, hu⟩

private theorem traceB23_ok_all (i j : Fin 68) :
    (dotModAuxG 2147483647 0 (traceB23ARowL i.val) (traceB23BTRowL j.val) +
      dotModAuxG 2147483647 0 (traceB23ARowR i.val) (traceB23BTRowR j.val)) % 2147483647 =
      if i.val = j.val then 1 else 0 := by
  have hrow : checkRowSlicePair traceB23ARowL traceB23ARowR traceB23BTRowL traceB23BTRowR i.val 0 68 = true := by
    have hch : ∀ s c : ℕ, s ≤ i.val → i.val < s + c → c ≤ 4 →
        TraceCert.allRange s (s + c) (fun r => checkRowSlicePair traceB23ARowL traceB23ARowR traceB23BTRowL traceB23BTRowR r 0 68) = true →
        checkRowSlicePair traceB23ARowL traceB23ARowR traceB23BTRowL traceB23BTRowR i.val 0 68 = true := by
      intro s c h1 h2 hc hok
      rw [TraceCert.allRange, allRange_eq_G] at hok
      exact allRangeAuxG_mem 8 s (s + c) _ (by omega) hok i.val h1 h2
    by_cases h0 : i.val < 4
    · exact hch 0 4 (by omega) h0 (by omega) traceB23_ok_0
    · by_cases h1 : i.val < 8
      · exact hch 4 4 (by omega) h1 (by omega) traceB23_ok_1
      · by_cases h2 : i.val < 12
        · exact hch 8 4 (by omega) h2 (by omega) traceB23_ok_2
        · by_cases h3 : i.val < 16
          · exact hch 12 4 (by omega) h3 (by omega) traceB23_ok_3
          · by_cases h4 : i.val < 20
            · exact hch 16 4 (by omega) h4 (by omega) traceB23_ok_4
            · by_cases h5 : i.val < 24
              · exact hch 20 4 (by omega) h5 (by omega) traceB23_ok_5
              · by_cases h6 : i.val < 28
                · exact hch 24 4 (by omega) h6 (by omega) traceB23_ok_6
                · by_cases h7 : i.val < 32
                  · exact hch 28 4 (by omega) h7 (by omega) traceB23_ok_7
                  · by_cases h8 : i.val < 36
                    · exact hch 32 4 (by omega) h8 (by omega) traceB23_ok_8
                    · by_cases h9 : i.val < 40
                      · exact hch 36 4 (by omega) h9 (by omega) traceB23_ok_9
                      · by_cases h10 : i.val < 44
                        · exact hch 40 4 (by omega) h10 (by omega) traceB23_ok_10
                        · by_cases h11 : i.val < 48
                          · exact hch 44 4 (by omega) h11 (by omega) traceB23_ok_11
                          · by_cases h12 : i.val < 52
                            · exact hch 48 4 (by omega) h12 (by omega) traceB23_ok_12
                            · by_cases h13 : i.val < 56
                              · exact hch 52 4 (by omega) h13 (by omega) traceB23_ok_13
                              · by_cases h14 : i.val < 60
                                · exact hch 56 4 (by omega) h14 (by omega) traceB23_ok_14
                                · by_cases h15 : i.val < 64
                                  · exact hch 60 4 (by omega) h15 (by omega) traceB23_ok_15
                                  · exact hch 64 4 (by omega) (by omega) (by omega) traceB23_ok_16
  unfold checkRowSlicePair at hrow
  rw [TraceCert.allRange, allRange_eq_G] at hrow
  have hj := beq_iff_eq.mp (allRangeAuxG_mem 8 0 68 _ (by decide) hrow j.val (Nat.zero_le _) j.isLt)
  have haux : ∀ acc x y, TraceCert.dotModAux acc x y = dotModAuxG 2147483647 acc x y := by
    intro acc x y
    induction x generalizing acc y with
    | nil => cases y <;> rfl
    | cons hd tl ih =>
      cases y with
      | nil => rfl
      | cons hd2 tl2 => exact ih _ tl2
  unfold TraceCert.dotModSplit at hj
  rw [haux, haux] at hj
  by_cases hij : i.val = j.val
  · simp [hij] at hj ⊢; exact hj
  · simp [hij] at hj ⊢; exact hj

private theorem traceB23A_nat_match (i j : Fin 68) :
    (if j.val < 34 then (traceB23ARowL i.val).getD j.val 0
     else (traceB23ARowR i.val).getD (j.val - 34) 0) = witB23EntryNat i.val j.val := by
  have hrow : checkB23NatRow i.val = true := by
    have hch : ∀ s : ℕ, s ≤ i.val → i.val < s + 2 →
        TraceCert.allRange s (s + 2) checkB23NatRow = true → checkB23NatRow i.val = true := by
      intro s h1 h2 hok
      rw [TraceCert.allRange, allRange_eq_G] at hok
      exact allRangeAuxG_mem 8 s (s + 2) _ (by omega) hok i.val h1 h2
    have h34 : ∀ b : Fin 34, i.val / 2 = b.val → checkB23NatRow i.val = true := by
      intro b hb
      fin_cases b
      all_goals dsimp at hb
      · exact hch 0 (by omega) (by omega) traceB23A_nat_ok_0
      · exact hch 2 (by omega) (by omega) traceB23A_nat_ok_1
      · exact hch 4 (by omega) (by omega) traceB23A_nat_ok_2
      · exact hch 6 (by omega) (by omega) traceB23A_nat_ok_3
      · exact hch 8 (by omega) (by omega) traceB23A_nat_ok_4
      · exact hch 10 (by omega) (by omega) traceB23A_nat_ok_5
      · exact hch 12 (by omega) (by omega) traceB23A_nat_ok_6
      · exact hch 14 (by omega) (by omega) traceB23A_nat_ok_7
      · exact hch 16 (by omega) (by omega) traceB23A_nat_ok_8
      · exact hch 18 (by omega) (by omega) traceB23A_nat_ok_9
      · exact hch 20 (by omega) (by omega) traceB23A_nat_ok_10
      · exact hch 22 (by omega) (by omega) traceB23A_nat_ok_11
      · exact hch 24 (by omega) (by omega) traceB23A_nat_ok_12
      · exact hch 26 (by omega) (by omega) traceB23A_nat_ok_13
      · exact hch 28 (by omega) (by omega) traceB23A_nat_ok_14
      · exact hch 30 (by omega) (by omega) traceB23A_nat_ok_15
      · exact hch 32 (by omega) (by omega) traceB23A_nat_ok_16
      · exact hch 34 (by omega) (by omega) traceB23A_nat_ok_17
      · exact hch 36 (by omega) (by omega) traceB23A_nat_ok_18
      · exact hch 38 (by omega) (by omega) traceB23A_nat_ok_19
      · exact hch 40 (by omega) (by omega) traceB23A_nat_ok_20
      · exact hch 42 (by omega) (by omega) traceB23A_nat_ok_21
      · exact hch 44 (by omega) (by omega) traceB23A_nat_ok_22
      · exact hch 46 (by omega) (by omega) traceB23A_nat_ok_23
      · exact hch 48 (by omega) (by omega) traceB23A_nat_ok_24
      · exact hch 50 (by omega) (by omega) traceB23A_nat_ok_25
      · exact hch 52 (by omega) (by omega) traceB23A_nat_ok_26
      · exact hch 54 (by omega) (by omega) traceB23A_nat_ok_27
      · exact hch 56 (by omega) (by omega) traceB23A_nat_ok_28
      · exact hch 58 (by omega) (by omega) traceB23A_nat_ok_29
      · exact hch 60 (by omega) (by omega) traceB23A_nat_ok_30
      · exact hch 62 (by omega) (by omega) traceB23A_nat_ok_31
      · exact hch 64 (by omega) (by omega) traceB23A_nat_ok_32
      · exact hch 66 (by omega) (by omega) traceB23A_nat_ok_33
    exact h34 ⟨i.val / 2, by omega⟩ rfl
  unfold checkB23NatRow checkB23NatRowL checkB23NatRowR at hrow
  simp only [Bool.and_eq_true, TraceCert.allRange, allRange_eq_G] at hrow
  by_cases hj : j.val < 34
  · rw [if_pos hj]
    exact beq_iff_eq.mp (allRangeAuxG_mem 8 0 34 _ (by decide) hrow.1 j.val (Nat.zero_le _) hj)
  · rw [if_neg hj]
    have h2 := beq_iff_eq.mp (allRangeAuxG_mem 8 0 34 _ (by decide) hrow.2 (j.val - 34) (Nat.zero_le _) (by omega))
    simpa [show 34 + (j.val - 34) = j.val by omega] using h2

private def traceB23WitMat : Matrix (Fin 68) (Fin 68) M31 :=
  Matrix.of fun i j =>
    ((if j.val < 34 then (traceB23ARowL i.val).getD j.val 0
      else (traceB23ARowR i.val).getD (j.val - 34) 0 : ℕ) : M31)

private theorem traceB23Poly_wit_lt16 (i j : Fin 68) (hi16 : i.val < 16) :
    evalTwo witV22T witY48T (traceB23Poly i j) = traceB23WitMat i j := by
  have hi24 : i.val < 24 := by omega
  simp only [traceB23Poly, traceB23WitMat, Matrix.of_apply, dite_eq_left hi24, traceB23A_nat_match]
  change evalTwo witV22T witY48T (MvPolynomial.C _) = _
  rw [evalTwoT_C, ← limb_qEvalM]
  unfold witB23EntryNat
  simp only [hi24, ↓reduceIte]
  have hql : ∀ (x : QNat4) (l : Fin 4), ((TraceCert.qLimbNat x l.val : ℕ) : M31) = limb (qNatToQM31 x) l := by
    intro x l; fin_cases l <;> rfl
  rw [hql _ ⟨i.val % 4, by omega⟩]
  congr 1
  unfold traceB23WeightQPoly
  have hk4 : i.val / 4 = 0 ∨ i.val / 4 = 1 ∨ i.val / 4 = 2 ∨ i.val / 4 = 3 := by omega
  rcases hk4 with hk | hk | hk | hk
  · simp only [hk, map_sub]
    rw [tSubNat_cast, tEqNat_wit_cast _ _ qAlpha (fun c => (qEvalM_witT_qAlpha c).symm),
        tEqNat_wit_cast _ _ qAlpha (fun c => (qEvalM_witT_qAlpha c).symm)]
  · simp only [hk, map_sub]
    rw [tSubNat_cast, tEqNat_wit_cast _ _ qSuccPoint tSuccPointNat_wit_cast,
        tEqNat_wit_cast _ _ qSuccPoint tSuccPointNat_wit_cast]
  · simp only [hk, map_sub]
    rw [tSubNat_cast, tEqNat_wit_cast _ _ qXor12Point tXor12PointNat_wit_cast,
        tEqNat_wit_cast _ _ qXor12Point tXor12PointNat_wit_cast]
  · simp only [hk, map_sub]
    rw [tSubNat_cast, tExtraNat_wit_cast, tExtraNat_wit_cast]

private theorem traceB23Poly_wit_circle (D0 D1 : QM31)
    (hD0 : D0 = (1 + qNatToQM31 TraceCert.witT0Nat ^ 2) ^ 512)
    (hD1 : D1 = (1 + qNatToQM31 TraceCert.witT1Nat ^ 2) ^ 512)
    (i j : Fin 68) (hi16 : ¬ i.val < 16) (hi24 : i.val < 24) :
    evalTwo witV22T witY48T (traceB23Poly i j) =
      (blockDiagClear68 (qm31Equiv.symm D0) (qm31Equiv.symm D1) * traceB23WitMat) i j := by
  have hm := allRangeAuxG_mem 8 0 68 _ (by decide) traceB23_meta_ok j.val (Nat.zero_le _) j.isLt
  simp only [decide_eq_true_eq] at hm
  have hql : ∀ (x : QNat4) (l : Fin 4), ((TraceCert.qLimbNat x l.val : ℕ) : M31) = limb (qNatToQM31 x) l := by
    intro x l; fin_cases l <;> rfl
  by_cases hi20 : i.val < 20
  · have hi_eq : i = ⟨16 + (i.val - 16), by omega⟩ := Fin.ext (by dsimp; omega)
    conv_rhs => rw [hi_eq]
    rw [blockDiagClear68_mul_16_19 _ _ _ ⟨i.val - 16, by omega⟩ j]
    have hvec : (fun t : Fin 4 => traceB23WitMat ⟨16 + t.val, by omega⟩ j) =
        limb ((if traceB23S j.val = 2 then qNatToQM31 TraceCert.witX0Nat
               else qNatToQM31 TraceCert.witX0Nat * qNatToQM31 TraceCert.witY0Nat) *
              PTOP.ProtocolRecords.lineBasis (traceB23K j.val) (qNatToQM31 TraceCert.witU0Nat) -
              (qNatToQM31 TraceCert.witX0Nat * qNatToQM31 TraceCert.witY0Nat) *
              PTOP.ProtocolRecords.lineBasis 255 (qNatToQM31 TraceCert.witU0Nat)) := by
      funext t
      simp only [traceB23WitMat, Matrix.of_apply, traceB23A_nat_match]
      unfold witB23EntryNat
      have hlt : 16 + t.val < 24 := by omega
      have hk4 : (16 + t.val) / 4 = 4 := by omega
      have hl : (16 + t.val) % 4 = t.val := by omega
      simp only [hlt, ↓reduceIte, hk4, hl]
      rw [hql _ t]
      apply congrArg (fun z => limb z t)
      have hklt : traceB23K j.val < 1024 := by omega
      by_cases hs2 : traceB23S j.val = 2
      · simp only [hs2, ↓reduceIte, tSubNat_cast, tMulNat_cast,
          tLineBasisNat_cast _ _ hklt, tLineBasisNat_cast 255 _ (by decide)]
      · simp only [hs2, ↓reduceIte, tSubNat_cast, tMulNat_cast,
          tLineBasisNat_cast _ _ hklt, tLineBasisNat_cast 255 _ (by decide)]
    rw [hvec, mulMat4_qm31_mulVec]
    simp only [traceB23Poly, Matrix.of_apply, dite_eq_left hi24]
    change evalTwo witV22T witY48T (MvPolynomial.C _) = _
    rw [evalTwoT_C, ← limb_qEvalM]
    have hl_eq : (⟨i.val % 4, by omega⟩ : Fin 4) = ⟨i.val - 16, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hl_eq]; congr 1
    have hk_eq : i.val / 4 = 4 := by omega
    unfold traceB23WeightQPoly
    simp only [hk_eq, map_sub]
    rw [clearedCircleChannel_map, clearedCircleChannel_map, qEvalM_witT_qT0, hD0,
        clearedCircleChannel_eval_qm31 _ _ hm.2.2.2.2.2 _ witT0T_den_ne_zero,
        clearedCircleChannel_eval_qm31 3 255 le_rfl _ witT0T_den_ne_zero, ← mul_sub]
    apply congrArg ((1 + qNatToQM31 TraceCert.witT0Nat ^ 2) ^ 512 * ·)
    rcases witXYU0_eq with ⟨hx, hy, hu⟩
    rw [hx, hy, hu]
    simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
  · have hi_eq : i = ⟨20 + (i.val - 20), by omega⟩ := Fin.ext (by dsimp; omega)
    conv_rhs => rw [hi_eq]
    rw [blockDiagClear68_mul_20_23 _ _ _ ⟨i.val - 20, by omega⟩ j]
    have hvec : (fun t : Fin 4 => traceB23WitMat ⟨20 + t.val, by omega⟩ j) =
        limb ((if traceB23S j.val = 2 then qNatToQM31 TraceCert.witX1Nat
               else qNatToQM31 TraceCert.witX1Nat * qNatToQM31 TraceCert.witY1Nat) *
              PTOP.ProtocolRecords.lineBasis (traceB23K j.val) (qNatToQM31 TraceCert.witU1Nat) -
              (qNatToQM31 TraceCert.witX1Nat * qNatToQM31 TraceCert.witY1Nat) *
              PTOP.ProtocolRecords.lineBasis 255 (qNatToQM31 TraceCert.witU1Nat)) := by
      funext t
      simp only [traceB23WitMat, Matrix.of_apply, traceB23A_nat_match]
      unfold witB23EntryNat
      have hlt : 20 + t.val < 24 := by omega
      have hk4 : (20 + t.val) / 4 = 5 := by omega
      have hl : (20 + t.val) % 4 = t.val := by omega
      simp only [hlt, ↓reduceIte, hk4, hl]
      rw [hql _ t]
      apply congrArg (fun z => limb z t)
      have hklt : traceB23K j.val < 1024 := by omega
      by_cases hs2 : traceB23S j.val = 2
      · simp only [hs2, ↓reduceIte, tSubNat_cast, tMulNat_cast,
          tLineBasisNat_cast _ _ hklt, tLineBasisNat_cast 255 _ (by decide)]
      · simp only [hs2, ↓reduceIte, tSubNat_cast, tMulNat_cast,
          tLineBasisNat_cast _ _ hklt, tLineBasisNat_cast 255 _ (by decide)]
    rw [hvec, mulMat4_qm31_mulVec]
    simp only [traceB23Poly, Matrix.of_apply, dite_eq_left hi24]
    change evalTwo witV22T witY48T (MvPolynomial.C _) = _
    rw [evalTwoT_C, ← limb_qEvalM]
    have hl_eq : (⟨i.val % 4, by omega⟩ : Fin 4) = ⟨i.val - 20, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hl_eq]; congr 1
    have hk_eq : i.val / 4 = 5 := by omega
    unfold traceB23WeightQPoly
    simp only [hk_eq, map_sub]
    rw [clearedCircleChannel_map, clearedCircleChannel_map, qEvalM_witT_qT1, hD1,
        clearedCircleChannel_eval_qm31 _ _ hm.2.2.2.2.2 _ witT1T_den_ne_zero,
        clearedCircleChannel_eval_qm31 3 255 le_rfl _ witT1T_den_ne_zero, ← mul_sub]
    apply congrArg ((1 + qNatToQM31 TraceCert.witT1Nat ^ 2) ^ 512 * ·)
    rcases witXYU1_eq with ⟨hx, hy, hu⟩
    rw [hx, hy, hu]
    simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]

theorem traceB23Poly_det_ne_zero : traceB23Poly.det ≠ 0 := by
  intro h0
  have hev0 : evalTwo witV22T witY48T traceB23Poly.det = 0 := by
    rw [← evalTwoHomT_apply, h0, map_zero]
  set D0 : QM31 := (1 + qNatToQM31 TraceCert.witT0Nat ^ 2) ^ 512
  set D1 : QM31 := (1 + qNatToQM31 TraceCert.witT1Nat ^ 2) ^ 512
  set L := blockDiagClear68 (qm31Equiv.symm D0) (qm31Equiv.symm D1)
  have hmat : traceB23Poly.map (evalTwoHomT witV22T witY48T) = L * traceB23WitMat := by
    ext i j
    rw [Matrix.map_apply, evalTwoHomT_apply]
    by_cases hi16 : i.val < 16
    · rw [blockDiagClear68_mul_lt16 _ _ _ _ _ hi16]
      exact traceB23Poly_wit_lt16 i j hi16
    · by_cases hi24 : i.val < 24
      · exact traceB23Poly_wit_circle D0 D1 rfl rfl i j hi16 hi24
      · rw [blockDiagClear68_mul_ge24 _ _ _ _ _ (by omega)]
        simp only [traceB23Poly, traceB23WitMat, Matrix.of_apply, dite_eq_right hi24, traceB23A_nat_match]
        unfold witB23EntryNat
        have hm := allRangeAuxG_mem 8 0 68 _ (by decide) traceB23_meta_ok j.val (Nat.zero_le _) j.isLt
        simp only [decide_eq_true_eq] at hm
        by_cases hi46 : i.val < 46
        · simp only [hi24, hi46, ↓reduceIte, ↓reduceDIte]
          split_ifs
          · rw [evalTwo_linePolyMv_t, witV22T, lineBasisNat_cast _ _ (by omega)]
          · rw [← evalTwoHomT_apply, map_zero]; simp
        · simp only [hi24, hi46, ↓reduceIte, ↓reduceDIte]
          rw [← evalTwoHomT_apply, map_sub, evalTwoHomT_apply, evalTwoHomT_apply,
              evalTwo_linePolyMv_t, witV22T]
          change _ - _ = (((AspisG34.G4aNat.subP _ _) : ℕ) : M31)
          rw [subP_cast, lineBasisNat_cast 255 _ (by decide)]
          apply congrArg (· - PTOP.ProtocolRecords.lineBasis 255 ((2 + (i.val - 46) : ℕ) : M31))
          split_ifs
          · rw [evalTwo_linePolyMv_t, witV22T, lineBasisNat_cast _ _ (by omega)]
          · rw [← evalTwoHomT_apply, map_zero]; simp
  have hdet_eq : evalTwo witV22T witY48T traceB23Poly.det = L.det * traceB23WitMat.det := by
    rw [← Matrix.det_mul, ← hmat, ← evalTwoHomT_apply, ← map_det_eq (evalTwoHomT witV22T witY48T) traceB23Poly]
  rw [hdet_eq] at hev0
  have hLne : L.det ≠ 0 := by
    refine blockDiagClear68_det_ne_zero _ _ (qm31Equiv.symm D0⁻¹) (qm31Equiv.symm D1⁻¹) ?_ ?_
    · rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 512 witT0T_den_ne_zero), map_one]
    · rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero 512 witT1T_den_ne_zero), map_one]
  have hAne : traceB23WitMat.det ≠ 0 := by
    have hd := traceB23_dims
    rw [TraceCert.allRange, allRange_eq_G] at hd
    have hdims : ∀ i : Fin 68, (traceB23ARowL i.val).length = 34 ∧
        (traceB23ARowR i.val).length = 34 ∧ (traceB23BTRowL i.val).length = 34 ∧
        (traceB23BTRowR i.val).length = 34 := by
      intro i
      have hi := allRangeAuxG_mem 8 0 68 _ (by decide) hd i.val (Nat.zero_le _) i.isLt
      simp only [Bool.and_eq_true, beq_iff_eq] at hi
      exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2, hi.2⟩
    exact det_ne_zero_of_split_inv (P := 2147483647) (m := 34)
      traceB23ARowL traceB23ARowR traceB23BTRowL traceB23BTRowR
      (fun i => (hdims i).1) (fun i => (hdims i).2.1)
      (fun j => (hdims j).2.2.1) (fun j => (hdims j).2.2.2) traceB23_ok_all
  exact mul_ne_zero hLne hAne hev0

theorem trace_b23_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge => (traceB23Mat fallback x).det = 0) ≤
      (4 : NNRat) / (FieldInstance54.P : NNRat) ^ 4 +
        ((1001 : NNRat) / 1000) * ((8411 : NNRat) / 262144 + (8600 : NNRat) / (FieldInstance54.P : NNRat)) := by
  let Ebad : AttemptChallenge → Prop := fun x => x.t0 * x.t0 + 1 = 0 ∨ x.t1 * x.t1 + 1 = 0
  let Epoly : AttemptChallenge → Prop := fun x =>
    evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec48Of x) traceB23Poly.det = 0
  have hmono : ∀ x : AttemptChallenge, (traceB23Mat fallback x).det = 0 → Ebad x ∨ Epoly x := by
    intro x hdet
    by_cases hb : Ebad x
    · exact Or.inl hb
    · right
      have ht0 : 1 + x.t0 ^ 2 ≠ 0 := fun h => hb (Or.inl (by linear_combination h))
      have ht1 : 1 + x.t1 ^ 2 ≠ 0 := fun h => hb (Or.inr (by linear_combination h))
      change evalTwo (fun q => nativeLineNode (x.queries q).val) (limbVec48Of x) traceB23Poly.det = 0
      rw [traceB23Poly_eval_det fallback x ht0 ht1, hdet, mul_zero]
  have hEpoly : failFrac Epoly ≤
      ((1001 : NNRat) / 1000) * ((8411 : NNRat) / 262144 + (8600 : NNRat) / (FieldInstance54.P : NNRat)) :=
    failFrac_native262144_chal48_sz_le traceB23Poly.det 8411 8600
      traceB23Poly_totalDegree traceB23Poly_coeffDeg traceB23Poly_det_ne_zero
  exact (failFrac_mono _ _ hmono).trans
    ((failFrac_or_le Ebad Epoly).trans (add_le_add g4a_t01_bad_failFrac_le hEpoly))

/-! ## 8. Unconditional closure of `traceGuard` (`≤ 35 / 1000`) and 3-open-guard union bound -/

theorem traceGuard_real_failFrac_le (fallback : QM31 × QM31) :
    failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.GuardModel.traceGuard (issuedOf fallback x)) ≤
      (35 : NNRat) / 1000 := by
  let E1 : AttemptChallenge → Prop := fun x =>
    (traceV0Mat (fun q => nativeLineNode (x.queries q).val)).det = 0
  let E2 : AttemptChallenge → Prop := fun x => (traceB23Mat fallback x).det = 0
  have hmono : ∀ x : AttemptChallenge,
      ¬ PTOP.GuardModel.traceGuard (issuedOf fallback x) → E1 x ∨ E2 x := by
    intro x hng
    by_contra h
    push Not at h
    exact hng (traceGuard_of_v0_b23_det_ne_zero fallback x h.1 h.2)
  refine (failFrac_mono _ _ hmono).trans ((failFrac_or_le E1 E2).trans ?_)
  refine (add_le_add trace_v0_real_failFrac_le (trace_b23_real_failFrac_le fallback)).trans ?_
  rw [← NNRat.coe_le_coe]
  push_cast [FieldInstance54.P]
  norm_num

/-- **G35 milestone 2 real-event per-attempt union bound (12 guards CLOSED, 3 open)**:
Closes `traceGuard` unconditionally at `≤ 35 / 1000`, bringing closed guards to `≤ 83 / 1000`.
Only THREE individual real-event open guard hypotheses remain: `earlySearch`, `G4d`, and
`G4eTailPass` (plus `badPole` at `≤ 4 / P^4`). -/
theorem real_perAttempt_refusal_bound_of_three_open_guards
    (fallback : QM31 × QM31)
    (badPole : QM31 → Finset QM31)
    (hpole : ∀ lam : QM31, (badPole lam).card ≤ 4096)
    (pGuard3 pG4d pG4eTail : NNRat)
    (hGuard3 : failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.GuardModel.earlySearch (issuedOf fallback x)) ≤ pGuard3)
    (hG4d : failFrac (fun x : AttemptChallenge =>
      ¬ PTOP.EndLink.G4d (matricesFixed (issuedOf fallback x))) ≤ pG4d)
    (hG4eTail : failFrac (fun x : AttemptChallenge =>
      ¬ G4eTailPass (matricesFixed (issuedOf fallback x))) ≤ pG4eTail) :
    failFrac (Refused fallback badPole) ≤
      (83 : NNRat) / 1000 + pGuard3 + pG4d + pG4eTail := by
  have h4 := real_perAttempt_refusal_bound_of_four_open_guards fallback badPole hpole
    pGuard3 ((35 : NNRat) / 1000) pG4d pG4eTail
    hGuard3 (traceGuard_real_failFrac_le fallback) hG4d hG4eTail
  refine h4.trans (le_of_eq ?_)
  have hadd : (48 : NNRat) / 1000 + (35 : NNRat) / 1000 = (83 : NNRat) / 1000 := by norm_num
  calc (48 : NNRat) / 1000 + pGuard3 + (35 : NNRat) / 1000 + pG4d + pG4eTail
      = ((48 : NNRat) / 1000 + (35 : NNRat) / 1000) + pGuard3 + pG4d + pG4eTail := by ring
    _ = (83 : NNRat) / 1000 + pGuard3 + pG4d + pG4eTail := by rw [hadd]

end AspisG35.Trace
