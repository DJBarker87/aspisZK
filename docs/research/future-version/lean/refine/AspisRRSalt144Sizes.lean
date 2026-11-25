import AspisRRSalt144Resample

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt144
open AspisRR.RoundSalt17

/-- These are the two separately listed parts of the doubled exclusion. -/
def seedTwo (n : Nat) : ℚ :=
  2 * (((4*n*(8*n-1) : Nat) : ℚ) / ((2:ℚ)^256-1))
def saltTwo (n : Nat) : ℚ :=
  2 * (((Fintype.card (DerivIndex n)).choose 2 : ℚ) / (2:ℚ)^256)

theorem exclusion_terms (n : Nat) :
    2 * combinedCollisionTerm n = seedTwo n + saltTwo n := by
  unfold combinedCollisionTerm seedTwo saltTwo
  ring

/-- One observed call: each charged contribution is below one contract unit. -/
theorem charged_terms_one :
    seedTwo 1 * (2:ℚ)^100 < 1 ∧ saltTwo 1 * (2:ℚ)^100 < 1 ∧
      RoundSalt143.entropyTerm 1 * (2:ℚ)^100 < 1 := by
  norm_num [seedTwo, saltTwo, RoundSalt131.derivation_count, Nat.choose_two_right,
    RoundSalt143.entropyTerm]

/-- At 1000 observed calls: each total is below 1000 contract units. -/
theorem charged_terms_thousand :
    seedTwo 1000 * (2:ℚ)^100 < 1000 ∧ saltTwo 1000 * (2:ℚ)^100 < 1000 ∧
      RoundSalt143.entropyTerm 1000 * (2:ℚ)^100 < 1000 := by
  norm_num [seedTwo, saltTwo, RoundSalt131.derivation_count, Nat.choose_two_right,
    RoundSalt143.entropyTerm]

/-- At 2^20 observed calls: each total is below 2^20 contract units. -/
theorem charged_terms_million :
    seedTwo (2^20) * (2:ℚ)^100 < 2^20 ∧ saltTwo (2^20) * (2:ℚ)^100 < 2^20 ∧
      RoundSalt143.entropyTerm (2^20) * (2:ℚ)^100 < 2^20 := by
  norm_num [seedTwo, saltTwo, RoundSalt131.derivation_count, Nat.choose_two_right,
    RoundSalt143.entropyTerm]

#print axioms exclusion_terms
#print axioms charged_terms_one
#print axioms charged_terms_thousand
#print axioms charged_terms_million
end AspisRR.RoundSalt144
end
