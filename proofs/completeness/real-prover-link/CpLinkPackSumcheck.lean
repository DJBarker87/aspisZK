import AspisHonestFinalRowsW5
import AspisHonestCertificate

/-!
# Round B (C2) Functional Correctness of `one_tx::pack` — Piece 2: Stage-D Sumcheck Certificate (`CpLinkPackSumcheck`)

Exact algebraic equivalence between the Stage-D 6-round sumcheck generator in Rust `one_tx::pack`
(`crates/aspis-r1-cost-probe/src/one_tx.rs:3091-3114`, `final_sumcheck_rounds`) and G32's
`AspisRefine.HonestFinalRowsW5.roundsFrom` / `AspisFuture.StageD.roundPoly` /
`AspisRefine.HonestCertificate.certificate`:

1. **`oneTx_half_mul_two`**: in `AspisWideTower.WideExact` (characteristic `2^31 - 1`),
   Rust's `half = M31(1 << 30)` satisfies `2 * half = 1`.
2. **`oneTxS0_eq_roundPoly_eval_zero`**, **`oneTxS1_eq_roundPoly_eval_one`**,
   **`oneTxS2_eq_roundPoly_eval_two`**, **`oneTxC2_eq_roundPoly_coeff_two`**:
   Rust's three-point evaluation `(s0, s1, s2)` and quadratic coefficient
   `c2 = (s2 - s1 - s1 + s0) * half` equal `(roundPoly N f u).eval 0` and `(roundPoly N f u).coeff 2`
   identically for every `N`, `f`, `u`.
3. **`oneTxFold_eq_stageD_fold`**:
   Rust's vector folding `v[2m] + (v[2m+1] - v[2m]) * r` equals `AspisFuture.StageD.fold (eK r) v`.
4. **`oneTxSumcheckRounds_eq_roundsFrom`** & **`oneTxSumcheckRounds_honest`**:
   For every challenge list `cs` and initial vectors `f, u : ℕ → EW`, `oneTxSumcheckRounds cs f u`
   equals G32's `AspisRefine.HonestFinalRowsW5.roundsFrom cs f u` identically, hence satisfies
   `CompleteV2.Arith.HonestRounds` and produces the exact same 384-byte `HonestCertificate.certificate`.
5. **`oneTxSumcheck_proverPoly_eq_roundPoly`**:
   Whenever `claim = ∑ j ∈ range (2 * N), f j * u j`, the verifier's reconstructed quadratic
   `proverPoly claim (oneTxS0 N f u) (oneTxC2 N f u)` equals `roundPoly N f u`, so its evaluation
   at `eK r` equals the next round's folded inner product `∑ m ∈ range N, oneTxFold r f m * oneTxFold r u m`.

32-bit compliant: no `System.Platform.numBits = 64`, no `I1.PlatformWord64`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace CpLink

open scoped BigOperators
open Finset Polynomial AspisR1
open AspisAcceptance (EW KQ)
open AspisFuture.StageD
open AspisRefine AspisRefine.HonestFinalRowsW5 AspisRefine.HonestCertificate

/-! ## 1. Exact Characteristic & `half = M31(1 << 30) = 2⁻¹` in `WideExact` -/

/-- `M31(1 << 30)` embedded into `AspisWideTower.WideExact` (`one_tx.rs:3096`). -/
def oneTxHalf : EW := ((2 ^ 30 : Nat) : EW)

private theorem m31_char_zero : ((2147483647 : Nat) : AspisV8R15.ExactTowerBase.M31Exact) = 0 := by
  decide

private theorem wide_char_zero : ((2147483647 : Nat) : EW) = 0 := by
  ext <;> decide

/-- Rust `half = M31(1 << 30)` is the exact multiplicative inverse of `2` in `WideExact`. -/
theorem oneTx_half_mul_two : (2 : EW) * oneTxHalf = 1 := by
  unfold oneTxHalf
  have hcast : (2 : EW) * ((2 ^ 30 : Nat) : EW) = ((2 * 2 ^ 30 : Nat) : EW) := by
    push_cast; rfl
  rw [hcast]
  have hnum : 2 * 2 ^ 30 = 2147483647 + 1 := by decide
  rw [hnum, Nat.cast_add, wide_char_zero, zero_add, Nat.cast_one]

theorem oneTx_two_ne_zero : (2 : EW) ≠ 0 := by
  intro h
  have h1 := oneTx_half_mul_two
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-! ## 2. Exact Model of `one_tx::final_sumcheck_rounds` (`one_tx.rs:3098-3113`) -/

/-- Constant term `s0` computed in `one_tx.rs:3102`. -/
def oneTxS0 (N : ℕ) (f u : ℕ → EW) : EW :=
  ∑ m ∈ range N, f (2 * m) * u (2 * m)

/-- Value at `1`, `s1`, computed in `one_tx.rs:3103`. -/
def oneTxS1 (N : ℕ) (f u : ℕ → EW) : EW :=
  ∑ m ∈ range N, f (2 * m + 1) * u (2 * m + 1)

/-- Value at `2`, `s2`, computed in `one_tx.rs:3104`. -/
def oneTxS2 (N : ℕ) (f u : ℕ → EW) : EW :=
  ∑ m ∈ range N,
    (f (2 * m + 1) + f (2 * m + 1) - f (2 * m)) *
    (u (2 * m + 1) + u (2 * m + 1) - u (2 * m))

/-- Quadratic coefficient `c2 = (s2 - s1 - s1 + s0) * half` (`one_tx.rs:3106`). -/
def oneTxC2 (N : ℕ) (f u : ℕ → EW) : EW :=
  (oneTxS2 N f u - oneTxS1 N f u - oneTxS1 N f u + oneTxS0 N f u) * oneTxHalf

/-- Vector fold `v[2m] + (v[2m+1] - v[2m]) * r` (`one_tx.rs:3110-3111`). -/
def oneTxFold (r : KQ) (v : ℕ → EW) (m : ℕ) : EW :=
  v (2 * m) + (v (2 * m + 1) - v (2 * m)) * LiteralOpeningView.eK r

/-- Exact functional model of `one_tx::final_sumcheck_rounds` over a challenge list `cs`. -/
def oneTxSumcheckRounds : List KQ → (ℕ → EW) → (ℕ → EW) → List (KQ × EW × EW)
  | [], _, _ => []
  | r :: rs, f, u =>
      (r, oneTxS0 (2 ^ rs.length) f u, oneTxC2 (2 ^ rs.length) f u) ::
        oneTxSumcheckRounds rs (oneTxFold r f) (oneTxFold r u)

/-! ## 3. Exact Equivalence with G32 `StageD.roundPoly` and `HonestFinalRowsW5.roundsFrom` -/

theorem oneTxS0_eq_roundPoly_eval_zero (N : ℕ) (f u : ℕ → EW) :
    oneTxS0 N f u = (roundPoly N f u).eval 0 := by
  unfold oneTxS0 roundPoly
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro m _
  simp [Polynomial.eval_mul, lin_eval]

theorem oneTxS1_eq_roundPoly_eval_one (N : ℕ) (f u : ℕ → EW) :
    oneTxS1 N f u = (roundPoly N f u).eval 1 := by
  unfold oneTxS1 roundPoly
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro m _
  simp [Polynomial.eval_mul, lin_eval]

theorem oneTxS2_eq_roundPoly_eval_two (N : ℕ) (f u : ℕ → EW) :
    oneTxS2 N f u = (roundPoly N f u).eval 2 := by
  unfold oneTxS2 roundPoly
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [Polynomial.eval_mul, lin_eval]
  ring

private theorem lin_mul_coeff_two (a0 a1 b0 b1 : EW) :
    (lin a0 a1 * lin b0 b1).coeff 2 = (a1 - a0) * (b1 - b0) := by
  unfold lin
  have h : (C (a1 - a0) * X + C a0) * (C (b1 - b0) * X + C b0) =
      C ((a1 - a0) * (b1 - b0)) * X ^ 2 +
      C ((a1 - a0) * b0 + a0 * (b1 - b0)) * X +
      C (a0 * b0) := by
    simp only [map_add, map_mul, map_sub]
    ring
  rw [h]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  simp

private theorem coeff_finset_sum (s : Finset ℕ) (p : ℕ → EW[X]) (k : ℕ) :
    (∑ m ∈ s, p m).coeff k = ∑ m ∈ s, (p m).coeff k := by
  simpa using (map_sum (Polynomial.lcoeff EW k) p s)

theorem oneTxC2_eq_roundPoly_coeff_two (N : ℕ) (f u : ℕ → EW) :
    oneTxC2 N f u = (roundPoly N f u).coeff 2 := by
  have hlin_sum :
      oneTxS2 N f u - oneTxS1 N f u - oneTxS1 N f u + oneTxS0 N f u =
        (2 : EW) * (roundPoly N f u).coeff 2 := by
    unfold oneTxS2 oneTxS1 oneTxS0 roundPoly
    rw [coeff_finset_sum, Finset.mul_sum]
    have hcomb :
        (∑ m ∈ range N, (f (2 * m + 1) + f (2 * m + 1) - f (2 * m)) *
            (u (2 * m + 1) + u (2 * m + 1) - u (2 * m))) -
          (∑ m ∈ range N, f (2 * m + 1) * u (2 * m + 1)) -
          (∑ m ∈ range N, f (2 * m + 1) * u (2 * m + 1)) +
          (∑ m ∈ range N, f (2 * m) * u (2 * m)) =
        ∑ m ∈ range N,
          ((f (2 * m + 1) + f (2 * m + 1) - f (2 * m)) *
              (u (2 * m + 1) + u (2 * m + 1) - u (2 * m)) -
            f (2 * m + 1) * u (2 * m + 1) -
            f (2 * m + 1) * u (2 * m + 1) +
            f (2 * m) * u (2 * m)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hcomb]
    apply Finset.sum_congr rfl
    intro m _
    rw [lin_mul_coeff_two]
    ring
  unfold oneTxC2
  rw [hlin_sum]
  calc (2 : EW) * (roundPoly N f u).coeff 2 * oneTxHalf
      = ((2 : EW) * oneTxHalf) * (roundPoly N f u).coeff 2 := by ring
    _ = 1 * (roundPoly N f u).coeff 2 := by rw [oneTx_half_mul_two]
    _ = (roundPoly N f u).coeff 2 := one_mul _

theorem oneTxFold_eq_stageD_fold (r : KQ) (v : ℕ → EW) :
    oneTxFold r v = AspisFuture.StageD.fold (LiteralOpeningView.eK r) v := by
  funext m
  unfold oneTxFold AspisFuture.StageD.fold
  ring

/-- **Exact Stage-D Certificate Equivalence (`one_tx::final_sumcheck_rounds` = G32 `roundsFrom`)**:
For every challenge list `cs` and every initial pair of vectors `f, u : ℕ → EW`,
`one_tx::final_sumcheck_rounds` emits the **identical** `(r, s0, c2)` sequence as G32's
`AspisRefine.HonestFinalRowsW5.roundsFrom`. -/
theorem oneTxSumcheckRounds_eq_roundsFrom (cs : List KQ) (f u : ℕ → EW) :
    oneTxSumcheckRounds cs f u = roundsFrom cs f u := by
  induction cs generalizing f u with
  | nil => rfl
  | cons r rs ih =>
      simp only [oneTxSumcheckRounds, roundsFrom,
        oneTxS0_eq_roundPoly_eval_zero, oneTxC2_eq_roundPoly_coeff_two,
        oneTxFold_eq_stageD_fold, ih]

/-- `one_tx::final_sumcheck_rounds` satisfies G32's `CompleteV2.Arith.HonestRounds` unconditionally. -/
theorem oneTxSumcheckRounds_honest (cs : List KQ) (f u : ℕ → EW) :
    CompleteV2.Arith.HonestRounds LiteralOpeningView.eK (oneTxSumcheckRounds cs f u) f u := by
  rw [oneTxSumcheckRounds_eq_roundsFrom]
  exact roundsFrom_honest cs f u

private theorem proverPoly_eq_of_deg_le_two {R : Type} [Field R]
    (g : R[X]) (cl c0 c2 : R)
    (hdeg : g.natDegree ≤ 2)
    (he0 : g.eval 0 = c0)
    (hc2 : g.coeff 2 = c2)
    (hsum : g.eval 0 + g.eval 1 = cl) :
    proverPoly cl c0 c2 = g := by
  have hc0 : g.coeff 0 = c0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, he0]
  have he1 : g.eval 1 = g.coeff 0 + g.coeff 1 + g.coeff 2 := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hc1 : g.coeff 1 = cl - c0 - c0 - c2 := by
    rw [he0, he1, hc0, hc2] at hsum
    linear_combination hsum
  ext k
  rcases k with _ | _ | _ | k'
  · unfold proverPoly; simp [hc0]
  · unfold proverPoly; simp [hc1]
  · unfold proverPoly; simp [hc2]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (proverPoly_natDegree cl c0 c2) (by omega : 2 < k' + 3)),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega : 2 < k' + 3))]

/-- When `claim = ∑ j < 2N, f j * u j`, the verifier's reconstructed quadratic
`proverPoly claim (oneTxS0 N f u) (oneTxC2 N f u)` equals `roundPoly N f u`, so its evaluation
at `eK r` equals the next round's folded inner product. -/
theorem oneTxSumcheck_proverPoly_eq_roundPoly (N : ℕ) (f u : ℕ → EW)
    (claim : EW) (hclaim : claim = ∑ j ∈ range (2 * N), f j * u j) :
    proverPoly claim (oneTxS0 N f u) (oneTxC2 N f u) = roundPoly N f u ∧
    ∀ r : KQ, (proverPoly claim (oneTxS0 N f u) (oneTxC2 N f u)).eval (LiteralOpeningView.eK r) =
      ∑ m ∈ range N, oneTxFold r f m * oneTxFold r u m := by
  have hpoly : proverPoly claim (oneTxS0 N f u) (oneTxC2 N f u) = roundPoly N f u :=
    proverPoly_eq_of_deg_le_two (roundPoly N f u) claim (oneTxS0 N f u) (oneTxC2 N f u)
      (roundPoly_natDegree_le N f u)
      (oneTxS0_eq_roundPoly_eval_zero N f u).symm
      (oneTxC2_eq_roundPoly_coeff_two N f u).symm
      (by rw [roundPoly_sum, hclaim])
  refine ⟨hpoly, fun r => ?_⟩
  rw [hpoly, roundPoly_eval]
  apply Finset.sum_congr rfl
  intro m _
  rw [oneTxFold_eq_stageD_fold, oneTxFold_eq_stageD_fold]

/-- For any 6 challenges `cs : Fin 6 → KQ`, the 384-byte `HonestCertificate.certificate` built
from `oneTxSumcheckRounds` equals the certificate built from G32's `roundsFrom`. -/
theorem oneTxSumcheck_certificate_eq_g32 (cs : Fin 6 → KQ) (f u : ℕ → EW) :
    HonestCertificate.certificate
      (fun i : Fin 6 =>
        (((oneTxSumcheckRounds (List.ofFn cs) f u)[i.val]?).map Prod.snd).getD (0, 0)) =
    HonestCertificate.certificate
      (fun i : Fin 6 =>
        (((roundsFrom (List.ofFn cs) f u)[i.val]?).map Prod.snd).getD (0, 0)) := by
  rw [oneTxSumcheckRounds_eq_roundsFrom]

#print axioms oneTx_half_mul_two
#print axioms oneTx_two_ne_zero
#print axioms oneTxS0_eq_roundPoly_eval_zero
#print axioms oneTxS1_eq_roundPoly_eval_one
#print axioms oneTxS2_eq_roundPoly_eval_two
#print axioms oneTxC2_eq_roundPoly_coeff_two
#print axioms oneTxFold_eq_stageD_fold
#print axioms oneTxSumcheckRounds_eq_roundsFrom
#print axioms oneTxSumcheckRounds_honest
#print axioms oneTxSumcheck_proverPoly_eq_roundPoly
#print axioms oneTxSumcheck_certificate_eq_g32

end CpLink
end
