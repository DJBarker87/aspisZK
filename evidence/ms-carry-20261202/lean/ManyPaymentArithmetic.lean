import Mathlib.Tactic
import ProviderCapacity

/-! Pure arithmetic only. No campaign/law inequality is assumed to have been
proved by this file. Q1/Q2 totals must be established on intermediate hybrids.
The four reuse terms remain visible and are never silently set to zero. -/
set_option autoImplicit false
namespace ManySpend.Arithmetic
open ManySpend.Capacity
open scoped BigOperators

/-- The selected one-payment bound, with its proved zero self-check term. -/
def oneLoss (Q1 Q2 : ℚ) : ℚ :=
  Q1 / 2^186 + (Q2 + 1256) / 2^159 + 1/2^108 + 1/2^200 + 56/2^190

/-- Sum of the local one-payment bounds. A,B are SUMS of local budgets. -/
def localTotal (n : Nat) (A B : ℚ) : ℚ :=
  A / 2^186 + (B + 1256*n) / 2^159 + n/2^108 + n/2^200 + 56*n/2^190

def total (n : Nat) (A B shared cross prog keys : ℚ) : ℚ :=
  localTotal n A B + shared + cross + prog + keys

theorem sum_oneLoss (n : Nat) (q1 q2 : Fin n → ℚ) :
    (∑ k, oneLoss (q1 k) (q2 k)) = localTotal n (∑ k, q1 k) (∑ k, q2 k) := by
  simp only [oneLoss, localTotal]
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact, decidable arithmetic criterion, with every reuse term. Multiplying
by 2^200 gives an equivalent polynomial inequality, not a sufficient heuristic. -/
theorem contract_iff (n W : Nat) (A B shared cross prog keys : ℚ) :
    total n A B shared cross prog keys ≤ ((W : ℚ) + n) / 2^100 ↔
      A * 2^14 + (B + 1256*n) * 2^41 + n*2^92 + n + 56*n*2^10 +
        (shared + cross + prog + keys) * 2^200 ≤ ((W : ℚ) + n) * 2^100 := by
  unfold total localTotal
  norm_num
  constructor <;> intro h <;> linarith

/-- Correct range of the nW term under a WORK-normalised contract. -/
theorem quadratic_work_iff (n W : Nat) :
    (n : ℚ)*W/2^159 ≤ ((W : ℚ)+n)/2^100 ↔
      (n : ℚ)*W ≤ ((W : ℚ)+n)*2^59 := by
  norm_num
  constructor <;> intro h <;> linarith

/-- The earlier nW <= 2^59 estimate instead describes an ABSOLUTE 2^-100 target. -/
theorem quadratic_absolute_iff (n W : Nat) :
    (n : ℚ)*W/2^159 ≤ 1/2^100 ↔ (n : ℚ)*W ≤ 2^59 := by
  norm_num
  constructor <;> intro h <;> linarith

/-- A safe uniform budget for either phase: observer work plus at most n
other provider executions, each bounded by the named native envelope. This
also covers repeated counting of the same continuation in different hybrids. -/
def phaseBudget (n W : Nat) : ℚ := (W : ℚ) + providerReadCap * n

def repeatedBudget (n W : Nat) : ℚ := n * phaseBudget n W

def conservativeTotal (n W : Nat) (shared cross prog keys : ℚ) : ℚ :=
  total n (repeatedBudget n W) (repeatedBudget n W) shared cross prog keys

/-- Pure monotonicity: actual summed budgets can replace the envelope. -/
theorem total_mono (n : Nat) {A B A' B' : ℚ} (hA : A ≤ A') (hB : B ≤ B')
    (shared cross prog keys : ℚ) :
    total n A B shared cross prog keys ≤ total n A' B' shared cross prog keys := by
  unfold total localTotal
  norm_num
  linarith

/-- Explicit useful range with half the contract reserved for reuse terms.
No restriction on W. The provider overhead is why the safe n ceiling is 2^33.
This is sufficient, while contract_iff gives the exact range. -/
theorem conservative_local_half (n W : Nat) (hn : n ≤ 2^33) :
    localTotal n (repeatedBudget n W) (repeatedBudget n W) ≤
      ((W : ℚ)+n)/2^101 := by
  have nn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have wn : (0 : ℚ) ≤ W := Nat.cast_nonneg W
  have nc : (n : ℚ) ≤ 2^33 := by exact_mod_cast hn
  have nw := mul_le_mul_of_nonneg_right nc wn
  have ns := mul_le_mul_of_nonneg_right nc nn
  have hb : repeatedBudget n W ≤ (2^33 : ℚ)*W + providerReadCap*2^33*n := by
    unfold repeatedBudget phaseBudget
    nlinarith [show (0 : ℚ) ≤ providerReadCap from Nat.cast_nonneg _]
  unfold localTotal
  rw [providerReadCap_eq] at hb
  norm_num at hb ⊢
  linarith

theorem conservative_contract (n W : Nat) (hn : n ≤ 2^33)
    (shared cross prog keys : ℚ)
    (reuse : shared + cross + prog + keys ≤ ((W : ℚ)+n)/2^101) :
    conservativeTotal n W shared cross prog keys ≤ ((W : ℚ)+n)/2^100 := by
  have h := conservative_local_half n W hn
  unfold conservativeTotal total
  norm_num at h reuse ⊢
  linarith

/-- Tight Q2 accounting gives a larger arithmetic range, IF a disjoint charging
proof establishes B <= W + providerReadCap*n. This premise is not a theorem
about an arbitrary campaign: a suffix oracle read can belong to many Q2_k. -/
theorem tight_local_half (n W : Nat) {A B : ℚ} (hn : n ≤ 2^58)
    (ha : A ≤ repeatedBudget n W) (hb : B ≤ phaseBudget n W) :
    localTotal n A B ≤ ((W : ℚ)+n)/2^101 := by
  have nn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have wn : (0 : ℚ) ≤ W := Nat.cast_nonneg W
  have nc : (n : ℚ) ≤ 2^58 := by exact_mod_cast hn
  have nw := mul_le_mul_of_nonneg_right nc wn
  have ns := mul_le_mul_of_nonneg_right nc nn
  dsimp only [repeatedBudget, phaseBudget] at ha hb
  rw [providerReadCap_eq] at ha hb
  have aa : A ≤ (2^58 : ℚ)*W + (providerReadCap : ℚ)*2^58*n := by
    rw [providerReadCap_eq]
    nlinarith
  rw [providerReadCap_eq] at aa
  unfold localTotal
  norm_num at aa hb ⊢
  linarith

/-- Shared suffix work is repeated in the family of continuations. There is
no arithmetic implication sum Q2_k <= W from Q2_k <= W alone. -/
theorem repeated_suffix (n W : Nat) : (∑ _k : Fin n, (W : ℚ)) = n*W := by simp

theorem tight_accounting_not_automatic :
    ¬ (∀ n W : Nat, (∑ _k : Fin n, (W : ℚ)) ≤ W) := by
  intro h
  have hh := h 2 1
  norm_num at hh

end ManySpend.Arithmetic
#print axioms ManySpend.Arithmetic.sum_oneLoss
#print axioms ManySpend.Arithmetic.contract_iff
#print axioms ManySpend.Arithmetic.quadratic_work_iff
#print axioms ManySpend.Arithmetic.quadratic_absolute_iff
#print axioms ManySpend.Arithmetic.conservative_local_half
#print axioms ManySpend.Arithmetic.conservative_contract
#print axioms ManySpend.Arithmetic.tight_local_half
#print axioms ManySpend.Arithmetic.tight_accounting_not_automatic
