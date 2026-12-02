import AspisRR155Witness

/-! Keep the doubly recursive cellCount out of numeral normalization.
The selected count18 theorem already uses its symbolic closed form. -/
namespace AspisRR.Round163BudgetArithmeticS7

theorem numerical_core (n : Nat) (h : n = 524287) :
    2*n + 1264 + 2*262144 = 1574126 := by omega

theorem numerical_Q :
    2*Round89.cellCount 18 + 1264 + 2*262144 = 1574126 :=
  numerical_core _ Round155.count18

#check numerical_Q
#print axioms numerical_core
#print axioms numerical_Q
end AspisRR.Round163BudgetArithmeticS7
