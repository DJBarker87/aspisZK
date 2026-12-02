import PartialWriterCellsS7Core
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! The old three-value auxiliary reads avoid the new partial-bit writes. -/
namespace I2.ValueAuxProtectedS7Core
set_option autoImplicit false
open PartialWriterCellsS7Core

theorem bit_read (j k : Nat) (hj : j < 3) :
    Protected (k%10) (1008 +
      (if k<10 then 2*j else if k<20 then 2*j+1 else (2*j) ^^^ 12)) := by
  interval_cases j <;> by_cases h10 : k<10 <;> by_cases h20 : k<20 <;>
    norm_num [Protected,h10,h20]

theorem xor_read (column j : Nat) (hj : j < 3) :
    Protected column (1008+((2*j) ^^^ 12)) := by
  interval_cases j <;> norm_num [Protected]

#print axioms bit_read
#print axioms xor_read
end I2.ValueAuxProtectedS7Core
