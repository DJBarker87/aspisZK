import Mathlib.Tactic.NormNum

/-! Dimension arithmetic only. The guard rank statements retain their public
record and passing-guard hypotheses. This is no rank certificate at a record.
The A-source carriers do not depend on the B trace inventory. -/
namespace PTOP.GuardCarryS5

theorem dimension_arithmetic :
    4 * (10 * 27) = (1080 : Nat) ∧
    10 * 112 + 8 * 213 = (2824 : Nat) ∧
    3680 - 860 = (2820 : Nat) ∧
    2824 + 1080 - 1084 = (2820 : Nat) ∧
    1080 + 2824 - 2820 = (1084 : Nat) ∧
    4 * (1 + 10 * 27) = (1084 : Nat) ∧
    1084 + 11 * 16 + 12 = (1272 : Nat) ∧
    1084 - 1080 = (4 : Nat) := by norm_num

#print axioms dimension_arithmetic
end PTOP.GuardCarryS5
