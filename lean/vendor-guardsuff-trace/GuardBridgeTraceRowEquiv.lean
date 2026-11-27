import TraceModelP
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-! Focused MSB chart proof, a port of the physical-injectivity core without
importing the older R0P dependency chain. Only TraceModelP.physicalRow is used.
No row table or numeric recurrence is evaluated. -/
noncomputable section
namespace PTOP.GuardBridgeTraceRowEquiv
open LinkModel TraceModelP SpecAttemptPivot
attribute [local instance] Classical.propDecidable Classical.decEq

/-- Bits above the ten-bit carrier vanish by the power bound. -/
theorem high_bit (r : Fin 1024) (i : Nat) (hi : 10 ≤ i) : r.val.testBit i=false := by
  apply Nat.testBit_eq_false_of_lt
  calc
    r.val < 2^10 := r.isLt
    _ ≤ 2^i := Nat.pow_le_pow_of_le Nat.one_lt_two hi

/-- Equality of the ten MSB-first coordinates implies equality of physical indices. -/
theorem row_injective : Function.Injective physicalRow := by
  intro r s h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<10
  · have he := congrFun h (⟨9-i,by omega⟩ : Fin 10)
    change r.val.testBit (9-(9-i))=s.val.testBit (9-(9-i)) at he
    have hr : 9-(9-i)=i := by omega
    simpa only [hr] using he
  · rw [high_bit r i (by omega),high_bit s i (by omega)]

/-- Cardinality supplies surjectivity; no Boolean-cube enumeration occurs. -/
def physEquiv : _root_.Equiv (Fin 1024) TraceRows :=
  _root_.Equiv.ofBijective physicalRow
    ((Fintype.bijective_iff_injective_and_card physicalRow).2 ⟨row_injective,by simp⟩)

/-- The chart is definitionally the requested MSB-first physicalRow. -/
theorem phys_apply (r : Fin 1024) : physEquiv r=physicalRow r := rfl

/-- Actual trace dependent row is the specification all-true pivot. This does
not identify it with the separately chosen physical-zero padding anchor. -/
theorem phys_last : physEquiv 1023=(allTrue : TraceRows) := by
  funext i
  fin_cases i <;> decide +kernel

theorem phys_zero : physEquiv 0=(fun _ => false : TraceRows) := by
  funext i
  simp [physEquiv,physicalRow]

#print axioms high_bit
#print axioms row_injective
#print axioms physEquiv
#print axioms phys_last
#print axioms phys_zero
end PTOP.GuardBridgeTraceRowEquiv
