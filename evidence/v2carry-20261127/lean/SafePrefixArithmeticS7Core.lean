import Mathlib.Tactic.NormNum

/-! Exact candidate-safe prefix count, isolated from the concrete prover. -/
namespace SafePrefixArithmeticS7Core
set_option autoImplicit false

theorem exact_count :
    (6+21345+4096+4*2^18)+2*524287+46 = (2122643:Nat) := by norm_num

theorem improves : (2122643:Nat) + 30 = 2122673 := by norm_num

#print axioms exact_count
#print axioms improves
end SafePrefixArithmeticS7Core
