import AspisRRKS7Numeric
import AspisRR216Ks

/-! Round 227, item 1: the two per-submission figures, side by side, as numeric identities.

* `proved_pass_window`: the per-pass charge that RR-KS rounds 5 and 7 PROVED for the present node
  address (`pass_expected_pathwise`, `passPath_le`): `verifierCharge40 + 909 * capMax`, between
  `25.8` and `25.9` units of `2^-100`.
* `passTarget` (round KS7, marked there ARITHMETIC ONLY): between `2.6` and `2.7` units.  It prices
  at most 66 node reads per pass as cached and every other node read as fresh.  No theorem about the
  verifier gives a pass-level weight bound at `passTarget`; `PassExpected passTarget` is not proved.
* `pass_ratio`: the proved charge is more than nine times the arithmetic target.
* `shiftEps_small`: the mass bound of the excluded event `Ev` (round 216), on the route used by
  round 224, is below `2^-127` for a log of at most `2^60` first reads, that is below `2^-27`
  units; the route-`ev` charge of a pass is therefore `verifierCharge40` plus a negligible term,
  not `909 * capMax`.

Model arithmetic only; no probability statement about the verifier. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round227
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts AspisPerStep.RowCharge
open AspisRR.RoundKS7

theorem proved_pass_ge : (258 / 10 : ℚ) / 2^100 ≤ verifierCharge40 + 909 * capMax := by
  have hc := AspisNumeric.capMax_ge
  have hv := AspisNumeric.verifierCharge40_ge
  norm_num at hc hv ⊢
  linarith

/-- The proved per-pass charge (round KS7 `passPath_le` gives the upper end). -/
theorem proved_pass_window :
    (258 / 10 : ℚ) / 2^100 ≤ verifierCharge40 + 909 * capMax ∧
      verifierCharge40 + 909 * capMax ≤ (259 / 10 : ℚ) / 2^100 :=
  ⟨proved_pass_ge, passPath_le⟩

/-- The arithmetic target (round KS7, `passTarget_ge`, `passTarget_le`). -/
theorem target_window :
    (26 / 10 : ℚ) / 2^100 ≤ passTarget ∧ passTarget ≤ (27 / 10 : ℚ) / 2^100 :=
  ⟨passTarget_ge, passTarget_le⟩

theorem pass_ratio : 9 * passTarget ≤ verifierCharge40 + 909 * capMax := by
  have h1 := passTarget_le
  have h2 := proved_pass_ge
  have h3 : (0:ℚ) < 1 / 2^100 := by positivity
  have e1 : (27 / 10 : ℚ) / 2^100 = (27 / 10) * (1 / 2^100) := by ring
  have e2 : (258 / 10 : ℚ) / 2^100 = (258 / 10) * (1 / 2^100) := by ring
  rw [e1] at h1
  rw [e2] at h2
  nlinarith

/-- The excluded event of the route used by round 224 has negligible mass at every budget used
in the sizes table. -/
theorem shiftEps_small (Q : Nat) (hQ : Q ≤ 2^60) :
    AspisRR.Round216.shiftEps Q ≤ 1 / (2:ℚ)^127 := by
  unfold AspisRR.Round216.shiftEps
  have h0 : (0:ℚ) ≤ Q := Nat.cast_nonneg _
  have h1 : (Q:ℚ) ≤ 2^60 := by exact_mod_cast hQ
  calc (Q:ℚ) * (257 * (Q:ℚ) / (256 ^ 32 : ℚ))
      ≤ (2:ℚ)^60 * (257 * (2:ℚ)^60 / (256 ^ 32 : ℚ)) := by gcongr
    _ ≤ 1 / (2:ℚ)^127 := by norm_num

#print axioms proved_pass_ge
#print axioms proved_pass_window
#print axioms target_window
#print axioms pass_ratio
#print axioms shiftEps_small
end AspisRR.Round227
end
