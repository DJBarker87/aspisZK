import AspisBlitzRustBadCircle
import BinCombinedMerkleCollision
import ProviderCapacity

/-! Step 4 of job rg4: exact arithmetic for the two rare events
(`kappa Ntot + N * (2 * circleCeiling)` vs `(work + submissions + calls) / 2^101`).

1. **Counterexample for total reads (`Ncall = providerReadCap = 28423216`)**:
   At `work = 0, submissions = 0, calls = 1`, `Ntot = 28423216`, and
   `28423216 * (2 * circleCeiling) ≈ 6.777 / 2^101 > 1 / 2^101`.
   Thus `kappa Ntot + Ntot * (2 * circleCeiling) ≤ (work + submissions + calls) / 2^101`
   is FALSE for the real `providerReadCap`.
2. **Exact true bound counting only squeeze reads (rows 25 & 26, or any `Nsq_call ≤ 4000000`)**:
   With `Ntot = work + calls * 28423216 + submissions * 1111` (for `kappa Ntot`)
   and `Nsq = work + calls * Nsq_call + submissions * 1111` (for `circleStepHit_lazy_sq`),
   `kappa Ntot + Nsq * (2 * circleCeiling) ≤ (work + submissions + calls) / 2^101`
   holds for ALL `work ≤ 2^100`, `submissions ≤ 2^100`, `calls ≤ 2^20`, and `Nsq_call ≤ 4000000`
   (including `Nsq_call = 2` for one attempt's row-25/26 squeezes, `Nsq_call = 16` for all 8
   attempts of `honestCallGuarded21`, and `Nsq_call = 1111`). -/
set_option autoImplicit false
noncomputable section
namespace AspisRRRustMass

open AspisR1
open AspisBlitzRustBad (circleCeiling circleCeiling_eq circleCeiling_nonneg)
open ManySpend.Capacity (providerReadCap providerReadCap_eq)

/-- Counterexample at `work = 0, submissions = 0, calls = 1` for `Ncall = providerReadCap = 28423216`:
`kappa 28423216 + 28423216 * (2 * circleCeiling) > 1 / 2^101`. -/
theorem total_read_bound_counterexample :
    let work := 0
    let submissions := 0
    let calls := 1
    let Ntot := work + calls * providerReadCap + submissions * 1111
    ((work + submissions + calls : Nat) : ℚ) / (2 : ℚ)^101 <
      BinCombinedMerkleCollision.kappa Ntot + (Ntot : ℚ) * (2 * circleCeiling) := by
  dsimp only
  rw [providerReadCap_eq]
  norm_num [BinCombinedMerkleCollision.kappa, circleCeiling_eq]

/-- Negation of the universal total-read inequality for `Ncall = providerReadCap = 28423216`. -/
theorem not_total_read_bound :
    ¬ (∀ work submissions calls : Nat,
        work ≤ 2^100 → submissions ≤ 2^100 → calls ≤ 2^20 →
        let Ntot := work + calls * providerReadCap + submissions * 1111
        BinCombinedMerkleCollision.kappa Ntot + (Ntot : ℚ) * (2 * circleCeiling) ≤
          ((work + submissions + calls : Nat) : ℚ) / (2 : ℚ)^101) := by
  intro h
  have h1 := h 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have h2 := total_read_bound_counterexample
  linarith

private theorem combined_coeff_le :
    (6 * (2 : ℚ)^112 * 28423216) / (256^32 : ℚ) + (4000000 : ℚ) * (2 * circleCeiling) ≤
      1 / (2 : ℚ)^101 := by
  norm_num [circleCeiling_eq]

/-- True arithmetic bound when charging `2 * circleCeiling` only on squeeze reads
(`Nsq_call ≤ 4000000` per honest call, while `kappa` still charges all `Ntot` reads
with `providerReadCap = 28423216`). -/
theorem rare_events_num_sq
    (work submissions calls Nsq_call : Nat)
    (hw : work ≤ 2^100) (hs : submissions ≤ 2^100) (hc : calls ≤ 2^20)
    (hsq : Nsq_call ≤ 4000000) :
    let Ntot := work + calls * providerReadCap + submissions * 1111
    let Nsq := work + calls * Nsq_call + submissions * 1111
    BinCombinedMerkleCollision.kappa Ntot + (Nsq : ℚ) * (2 * circleCeiling) ≤
      ((work + submissions + calls : Nat) : ℚ) / (2 : ℚ)^101 := by
  dsimp only
  rw [providerReadCap_eq]
  set Ntot : Nat := work + calls * 28423216 + submissions * 1111
  set Nsq : Nat := work + calls * Nsq_call + submissions * 1111
  set S : ℚ := ((work + submissions + calls : Nat) : ℚ)
  have hS0 : 0 ≤ S := Nat.cast_nonneg _
  have hNtot_nat_cap : Ntot ≤ 2^112 := by
    have h1 : work ≤ 2^100 := hw
    have h2 : calls * 28423216 ≤ 2^20 * 28423216 := Nat.mul_le_mul_right _ hc
    have h3 : submissions * 1111 ≤ 2^100 * 1111 := Nat.mul_le_mul_right _ hs
    have h4 : 2^100 + 2^20 * 28423216 + 2^100 * 1111 ≤ 2^112 := by norm_num
    omega
  have hNtot_cap : (Ntot : ℚ) ≤ (2 : ℚ)^112 := by exact_mod_cast hNtot_nat_cap
  have hNtot_lin_nat : Ntot ≤ 28423216 * (work + submissions + calls) := by
    have : work + calls * 28423216 + submissions * 1111 ≤
        28423216 * (work + submissions + calls) := by omega
    exact this
  have hNtot_lin : (Ntot : ℚ) ≤ 28423216 * S := by dsimp only [S]; exact_mod_cast hNtot_lin_nat
  have hNtot_sq : (Ntot : ℚ)^2 ≤ (2 : ℚ)^112 * (28423216 * S) := by
    have h0 : (0 : ℚ) ≤ (Ntot : ℚ) := Nat.cast_nonneg _
    have hcap0 : (0 : ℚ) ≤ (2 : ℚ)^112 := by positivity
    nlinarith
  have hkappa : BinCombinedMerkleCollision.kappa Ntot ≤
      ((6 * (2 : ℚ)^112 * 28423216) / (256^32 : ℚ)) * S := by
    unfold BinCombinedMerkleCollision.kappa
    have hden : (0 : ℚ) < (256^32 : ℚ) := by positivity
    rw [show ((6 * (2 : ℚ)^112 * 28423216) / (256^32 : ℚ)) * S =
      (6 * ((2 : ℚ)^112 * (28423216 * S))) / (256^32 : ℚ) by ring]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  have hNsq_lin_nat : Nsq ≤ 4000000 * (work + submissions + calls) := by
    have h1 : calls * Nsq_call ≤ calls * 4000000 := Nat.mul_le_mul_left _ hsq
    omega
  have hNsq_lin : (Nsq : ℚ) ≤ 4000000 * S := by dsimp only [S]; exact_mod_cast hNsq_lin_nat
  have hcirc : (Nsq : ℚ) * (2 * circleCeiling) ≤ (4000000 * (2 * circleCeiling)) * S := by
    have hc2 : 0 ≤ 2 * circleCeiling := by linarith [circleCeiling_nonneg]
    calc (Nsq : ℚ) * (2 * circleCeiling)
        ≤ (4000000 * S) * (2 * circleCeiling) := mul_le_mul_of_nonneg_right hNsq_lin hc2
      _ = (4000000 * (2 * circleCeiling)) * S := by ring
  have hsum : BinCombinedMerkleCollision.kappa Ntot + (Nsq : ℚ) * (2 * circleCeiling) ≤
      ((6 * (2 : ℚ)^112 * 28423216) / (256^32 : ℚ) + 4000000 * (2 * circleCeiling)) * S := by
    linarith
  calc BinCombinedMerkleCollision.kappa Ntot + (Nsq : ℚ) * (2 * circleCeiling)
      ≤ ((6 * (2 : ℚ)^112 * 28423216) / (256^32 : ℚ) + 4000000 * (2 * circleCeiling)) * S := hsum
    _ ≤ (1 / (2 : ℚ)^101) * S := mul_le_mul_of_nonneg_right combined_coeff_le hS0
    _ = S / (2 : ℚ)^101 := by ring

/-- Specialization to 2 row-25/26 squeeze reads per honest call (1 attempt) and
16 row-25/26 squeeze reads per honest call (all 8 attempts of `honestCallGuarded21`). -/
theorem rare_events_num_row25_26_8attempts
    (work submissions calls : Nat)
    (hw : work ≤ 2^100) (hs : submissions ≤ 2^100) (hc : calls ≤ 2^20) :
    let Ntot := work + calls * providerReadCap + submissions * 1111
    let Nsq := work + calls * 16 + submissions * 1111
    BinCombinedMerkleCollision.kappa Ntot + (Nsq : ℚ) * (2 * circleCeiling) ≤
      ((work + submissions + calls : Nat) : ℚ) / (2 : ℚ)^101 :=
  rare_events_num_sq work submissions calls 16 hw hs hc (by norm_num)

#check @total_read_bound_counterexample
#print axioms total_read_bound_counterexample
#check @not_total_read_bound
#print axioms not_total_read_bound
#check @rare_events_num_sq
#print axioms rare_events_num_sq
#check @rare_events_num_row25_26_8attempts
#print axioms rare_events_num_row25_26_8attempts

end AspisRRRustMass
end
