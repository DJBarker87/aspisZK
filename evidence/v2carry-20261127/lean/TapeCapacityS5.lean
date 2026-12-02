import Mathlib.Tactic

/-! Pure arithmetic for the retained answer-tape envelope. -/
namespace PTOP.TapeCapacityS5

theorem mask_slack : 21345 * 16 + 480 = 8 * 42750 := by norm_num

theorem mask_exact : 21345 * 16 = 8 * 42690 := by norm_num

theorem mask_capacity : 21345 * 16 ≤ 8 * 42690 := mask_exact.le

theorem old_envelope : 42690 ≤ 42750 := by norm_num

theorem d_capacity : 4096 * 16 = 8 * 8192 := by norm_num

theorem answer_bounds : 42690 ≤ 2^64 ∧ 8192 ≤ 2^64 := by norm_num

#check mask_slack
#print axioms mask_slack
#print axioms mask_exact
#print axioms old_envelope
#print axioms mask_capacity
#print axioms d_capacity
#print axioms answer_bounds
end PTOP.TapeCapacityS5
