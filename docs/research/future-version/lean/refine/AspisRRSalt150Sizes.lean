import AspisRRSalt150Census

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt150

/-- The two separate per-read, per-coordinate coefficients, in contract units. -/
def seedReadUnits (n : Nat) : ℚ := (8*n:Nat) * (2:ℚ)^100 / ((2:ℚ)^256-1)
def leafReadUnits : ℚ := 1/(2:ℚ)^155

theorem guess_rate_units (n : Nat) :
    guessRate n * (2:ℚ)^100 = seedReadUnits n + leafReadUnits := by
  norm_num [guessRate,seedReadUnits,leafReadUnits]
  ring

/-- Conservatively assign one full call's coordinate census to each of these
query terms. These are conditional on Z, not free honest-call charges. -/
def seedCallUnits (n Z : Nat) : ℚ := (24*262144:Nat) * (Z:ℚ) * seedReadUnits n
def leafCallUnits (Z : Nat) : ℚ := (24*262144:Nat) * (Z:ℚ) * leafReadUnits

theorem queried_terms_one :
    seedCallUnits 1 1 < 1 ∧ leafCallUnits 1 < 1 ∧
    seedCallUnits 1 (2^40) < 1 ∧ leafCallUnits (2^40) < 1 := by
  norm_num [seedCallUnits,leafCallUnits,seedReadUnits,leafReadUnits]

theorem queried_terms_million :
    seedCallUnits (2^20) 1 < 1 ∧ leafCallUnits 1 < 1 ∧
    seedCallUnits (2^20) (2^40) < 1 ∧ leafCallUnits (2^40) < 1 := by
  norm_num [seedCallUnits,leafCallUnits,seedReadUnits,leafReadUnits]

theorem no_read_no_query_charge (n : Nat) :
    seedCallUnits n 0 = 0 ∧ leafCallUnits 0 = 0 := by
  simp only [seedCallUnits,leafCallUnits,Nat.cast_zero,mul_zero,zero_mul,and_self]

#print axioms guess_rate_units
#print axioms queried_terms_one
#print axioms queried_terms_million
#print axioms no_read_no_query_charge
end AspisRR.RoundSalt150
end
