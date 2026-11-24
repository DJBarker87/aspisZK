import AspisRRKS9Layout

/-! Width restatement for post-binding public statements. -/
namespace AspisRR.RoundKS10

theorem width_not_public_family (P : Nat) (hP : P % 4 = 0) :
    P ≠ 66 ∧ 112 + P ≠ 66 ∧ 75 + P ≠ 66 := by omega

theorem width_transfer : 1520 ≠ 66 ∧ 112 + 1520 ≠ 66 ∧ 75 + 1520 ≠ 66 :=
  width_not_public_family 1520 (by decide)

theorem width_withdrawal : 1524 ≠ 66 ∧ 112 + 1524 ≠ 66 ∧ 75 + 1524 ≠ 66 :=
  width_not_public_family 1524 (by decide)

theorem init_lengths : 75 + 1520 = 1595 ∧ 75 + 1524 = 1599 := by decide

#print axioms width_not_public_family
#print axioms width_transfer
#print axioms width_withdrawal
#print axioms init_lengths
end AspisRR.RoundKS10
