import CampArithmeticCore
import CampEndpoints
import FootprintTDef
import ManyPaymentBoundNamed
import SimFreshBound
import SimConsBound

set_option autoImplicit false
namespace ManySpend.Camp
open HonestCall ManySpend.CampaignBound

def work (q k n : Nat) : Nat := q + k*1111 + n

theorem work_covers (q k n : Nat) :
    (budget q k n).work + (budget q k n).submissions*1111 + 0*0 ≤ work q k n := by
  simp only [budget, work, Nat.zero_mul, Nat.add_zero]
  omega

theorem counted_calls (q k n : Nat) : (budget q k n).calls ≤ work q k n := by
  simp only [budget, work]
  omega

theorem calls_ceiling (n : Nat) (hn : n ≤ 2^20) : n ≤ 2^32 := by omega

/-- The conservative footprint includes all provider reads and all patch entries.
No upper bound on q or k is necessary; n is in [1,2^20]. -/
theorem arithmetic (q k n : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 2^20) :
    8 * (budget q k n).calls * (0 : ℚ) +
      3 * (budget q k n).calls * ManySpend.Arithmetic.keyTerm n PTOP.CallLawPivot.K 0 +
      ManySpend.Arithmetic.progTerm (budget q k n).calls n (footprintT 1111 0 0 (budget q k n))
        ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved ≤ (work q k n : ℚ)/2^101 := by
  have hnW : (n : ℚ) ≤ work q k n := by exact_mod_cast counted_calls q k n
  have hW1 : (1 : ℚ) ≤ work q k n := (by exact_mod_cast hn1 : (1:ℚ) ≤ n).trans hnW
  have hfoot : footprintT 1111 0 0 (budget q k n) ≤ (work q k n : ℚ) + 28428493*(n:ℚ) + 1 := by
    simp only [footprintT, bnd, budget, work, ManySpend.Capacity.providerReadCap_eq]
    push_cast
    ring_nf
    linarith [Nat.cast_nonneg (α := ℚ) n]
  have core := arithmetic_core (n:ℚ) ((n-1:Nat):ℚ) (work q k n) (footprintT 1111 0 0 (budget q k n))
    (Nat.cast_nonneg _) (by exact_mod_cast hn) (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1)
    hnW hW1 (Nat.cast_nonneg _) hfoot
  rw [ManySpend.SimFresh.epsPProved_eq, ManySpend.SimCons.epsCProved_eq]
  convert core using 1 <;> simp only [budget, ManySpend.Arithmetic.keyTerm, ManySpend.Arithmetic.progTerm,
    PTOP.CallLawPivot.K, Nat.mul_zero, Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat,
    mul_zero, zero_add, mul_assoc, mul_div_assoc] <;> ring

end ManySpend.Camp
#print axioms ManySpend.Camp.work_covers
#print axioms ManySpend.Camp.counted_calls
#print axioms ManySpend.Camp.calls_ceiling
#print axioms ManySpend.Camp.arithmetic
