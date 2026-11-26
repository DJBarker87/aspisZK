import AspisRRSalt151Sizes
import AspisRRSalt154Mass

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt154
open AspisRR.RoundSalt143 AspisRR.RoundSalt144
open AspisRR.RoundSalt150 AspisRR.RoundSalt151

/-- The six terms of common_union_mass_bound, in units of 2^-100. -/
def unionUnits (n Z : Nat) : ℚ :=
  candidateCallUnits 66 + seedCallUnits n Z + leafCallUnits Z +
    amplifiedSeedUnits n + amplifiedSaltUnits n + amplifiedEntropyUnits n

theorem union_units_formula (n Z : Nat) :
    unionUnits n Z = (6291456:ℚ) *
      (66/(2:ℚ)^256 + (8*n:Nat)*(Z:ℚ)/((2:ℚ)^256-1) + 2*Z/(2:ℚ)^256 +
        seedTwo n + saltTwo n + entropyTerm n) * (2:ℚ)^100 := by
  unfold unionUnits candidateCallUnits seedCallUnits leafCallUnits
    amplifiedSeedUnits amplifiedSaltUnits amplifiedEntropyUnits
    seedReadUnits leafReadUnits callCoordinates
  norm_num
  ring

/-- Local union accounting only; this is not an END endpoint size table. -/
theorem union_contract_checks :
    unionUnits 1 1 < 1 ∧ unionUnits 1 (2^40) < 1 ∧
    unionUnits 1000 1 < 1 ∧ unionUnits 1000 (2^40) < 1 := by
  norm_num [unionUnits, candidateCallUnits, seedCallUnits, leafCallUnits,
    amplifiedSeedUnits, amplifiedSaltUnits, amplifiedEntropyUnits,
    seedReadUnits, leafReadUnits, callCoordinates, seedTwo, saltTwo,
    RoundSalt131.derivation_count, Nat.choose_two_right, entropyTerm]

#print axioms union_units_formula
#print axioms union_contract_checks
end AspisRR.RoundSalt154
end
