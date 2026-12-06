import CampOwnArithmeticCore
import CampOwnEndpoints
import ManyPaymentBoundNamed
import SimFreshBound
import SimConsBound
import ProviderCapacity

set_option autoImplicit false
namespace ManySpend.CampOwn
open HonestCall ManySpend.CampaignBound

/-- Contract attack work: 1 unit per direct oracle query `q`, 1 per verifier
submission `k`, 1 per honest call `n`, and 1 per own-prover call `p`.
Internal reads of own-prover calls (`p * providerReadCap`) and verifier calls
(`k * 1111`) are charged inside `phase` and absorbed into the denominator. -/
def work (q k n p : Nat) : Nat := q + k + n + p

def phase (q k n p : Nat) : Nat :=
  bnd 1111 ManySpend.Capacity.providerReadCap ManySpend.Capacity.providerReadCap
    (q + p * ManySpend.Capacity.providerReadCap) k n p

/-- Footprint path bound matching `ManySpend.AttCampaignBound.footprintT`. -/
def footprintT (V Pw Np : Nat) (b : HonestCall.Budget) : ℚ :=
  ((bnd V Pw ManySpend.Capacity.providerReadCap b.work b.submissions b.calls Np +
    b.calls * 1437 + 1 : Nat) : ℚ)

theorem workCovers_reads (q k n p : Nat) :
    (budget ManySpend.Capacity.providerReadCap q k n p).work +
      (budget ManySpend.Capacity.providerReadCap q k n p).submissions * 1111 +
      p * ManySpend.Capacity.providerReadCap =
    q + k * 1111 + 2 * p * ManySpend.Capacity.providerReadCap := by
  simp only [budget]
  ring

/-- Exact symbolic left side with `p` own-prover calls and initial nonce store
length `L` (`initLen = L + L`). -/
theorem exact_bound (q k n p L : Nat) :
    ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K (L + L)
      (phase q k n p) (phase q k n p) 0 ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (footprintT 1111 ManySpend.Capacity.providerReadCap p
        (budget ManySpend.Capacity.providerReadCap q k n p)) =
      bound n ((n - 1 : Nat) : ℚ)
        (q + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + 28423216 * (n : ℚ))
        (q + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + 28424653 * (n : ℚ) + 1)
        (L : ℚ) := by
  rw [ManySpend.SimFresh.epsPProved_eq, ManySpend.SimCons.epsCProved_eq]
  simp only [ManySpend.Arithmetic.manyPaymentBound, ManySpend.Arithmetic.localTotal,
    ManySpend.Arithmetic.keyTerm, ManySpend.Arithmetic.progTerm, PTOP.CallLawPivot.K,
    phase, footprintT, bnd, budget, ManySpend.Capacity.providerReadCap_eq]
  push_cast
  unfold bound
  ring

/-- Clean `(q + k + n + p) / 2^100` bound for every `q, k, p`, `1 ≤ n ≤ 2^20`,
and initial nonce-store length `L ≤ 2^80`. -/
theorem arithmetic (q k n p L : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hL : L ≤ 2^80) :
    ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K (L + L)
      (phase q k n p) (phase q k n p) 0 ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (footprintT 1111 ManySpend.Capacity.providerReadCap p
        (budget ManySpend.Capacity.providerReadCap q k n p)) ≤ (work q k n p : ℚ) / 2^100 := by
  rw [exact_bound]
  have hW : (n : ℚ) ≤ work q k n p := by
    exact_mod_cast (show n ≤ work q k n p by unfold work; omega)
  have hW1 : (1 : ℚ) ≤ work q k n p := (by exact_mod_cast hn1 : (1 : ℚ) ≤ n).trans hW
  apply bound_le _ _ _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast hn)
    (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1)
    (Nat.cast_nonneg _) (by exact_mod_cast hL) hW hW1 (by positivity)
  · unfold work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p]
  · positivity
  · unfold work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p,
      show (1 : ℚ) ≤ n by exact_mod_cast hn1]

/-- Unconditional bound for ANY initial nonce-store length `L`, carrying the
exact extra term `96 * n * L / 2^190`. -/
theorem arithmetic_unbounded (q k n p L : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 2^20) :
    ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K (L + L)
      (phase q k n p) (phase q k n p) 0 ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (footprintT 1111 ManySpend.Capacity.providerReadCap p
        (budget ManySpend.Capacity.providerReadCap q k n p)) ≤
      (work q k n p : ℚ) / 2^100 + 96 * (n : ℚ) * (L : ℚ) / 2^190 := by
  rw [exact_bound]
  have hW : (n : ℚ) ≤ work q k n p := by
    exact_mod_cast (show n ≤ work q k n p by unfold work; omega)
  have hW1 : (1 : ℚ) ≤ work q k n p := (by exact_mod_cast hn1 : (1 : ℚ) ≤ n).trans hW
  apply bound_le_unbounded _ _ _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast hn)
    (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) hW hW1 (by positivity)
  · unfold work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p]
  · positivity
  · unfold work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p,
      show (1 : ℚ) ≤ n by exact_mod_cast hn1]

end ManySpend.CampOwn
#print axioms ManySpend.CampOwn.workCovers_reads
#print axioms ManySpend.CampOwn.exact_bound
#print axioms ManySpend.CampOwn.arithmetic
#print axioms ManySpend.CampOwn.arithmetic_unbounded
