import CampMetricCore
import CampEndpoints
import FootprintTDef
import ManyPaymentBoundNamed
import SimFreshBound
import SimConsBound

set_option autoImplicit false
namespace ManySpend.CampMetric
open HonestCall ManySpend.CampaignBound

/-- Contract attack work plus the requested honest-call allowance. -/
def work (q k n : Nat) : Nat := q + k + n

def phase (q k n : Nat) : Nat := bnd 1111 0 ManySpend.Capacity.providerReadCap q k n 0

/-- Exact symbolic left side, retaining all 1,111 verifier reads per submission. -/
theorem exact_bound (q k n : Nat) :
    ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K 0
      (phase q k n) (phase q k n) 0 ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (footprintT 1111 0 0 (ManySpend.Camp.budget q k n)) =
      bound n ((n-1:Nat):ℚ) (q + 1111*(k:ℚ) + 28423216*(n:ℚ))
        (q + 1111*(k:ℚ) + 28424653*(n:ℚ) + 1) := by
  rw [ManySpend.SimFresh.epsPProved_eq, ManySpend.SimCons.epsCProved_eq]
  simp only [ManySpend.Arithmetic.manyPaymentBound, ManySpend.Arithmetic.localTotal,
    ManySpend.Arithmetic.keyTerm, ManySpend.Arithmetic.progTerm, PTOP.CallLawPivot.K,
    phase, footprintT, bnd, ManySpend.Camp.budget, ManySpend.Capacity.providerReadCap_eq]
  push_cast
  unfold bound
  ring

/-- Full unrounded bound in contract units, for every q,k and 1≤n≤2^20. -/
theorem arithmetic (q k n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 2^20) :
    ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K 0
      (phase q k n) (phase q k n) 0 ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (footprintT 1111 0 0 (ManySpend.Camp.budget q k n)) ≤ (work q k n : ℚ)/2^100 := by
  rw [exact_bound]
  have hW : (n:ℚ) ≤ work q k n := by
    exact_mod_cast (show n ≤ work q k n by unfold work; omega)
  have hW1 : (1:ℚ) ≤ work q k n := (by exact_mod_cast hn1 : (1:ℚ) ≤ n).trans hW
  apply bound_le _ _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast hn)
    (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) hW hW1 (by positivity)
  · unfold work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k, Nat.cast_nonneg (α := ℚ) n]
  · positivity
  · unfold work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k, Nat.cast_nonneg (α := ℚ) n,
      show (1:ℚ) ≤ n by exact_mod_cast hn1]
end ManySpend.CampMetric
#print axioms ManySpend.CampMetric.exact_bound
#print axioms ManySpend.CampMetric.arithmetic
