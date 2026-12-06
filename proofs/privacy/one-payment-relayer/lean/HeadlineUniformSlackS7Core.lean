import ExactHeadlineArithmeticS5

/-! Keep the uniform-charge difference symbolic, avoiding a third copied
N_call-derived numeral in the proof of uniform_part_le_old55. -/
namespace PTOP.HeadlineUniformSlackS7Core

theorem difference (Q A R U D : ℚ) :
    Q*R*(2*A*1)/D - A*(Q*(U/D)) = Q*(A*(2*R-U))/D := by ring

theorem gap_nonneg (n : Nat) :
    (0 : ℚ) ≤ 2*((n : ℚ)+264)-((n : ℚ)+256) := by
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  linarith

#print axioms difference
#print axioms gap_nonneg
end PTOP.HeadlineUniformSlackS7Core
