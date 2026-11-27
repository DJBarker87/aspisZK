import SatPayment
import SatNativeShift
import SatReadbackCore

noncomputable section
namespace PTOP.Satisfier.Payment
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

private theorem bit_as_sum (b : Bool) (n : Nat) :
    Nat.bit b n = 2*n + b.toNat := by
  cases b <;> simp [Nat.bit, Nat.two_mul]

private theorem ite_as_mul (b : Bool) (n : Nat) :
    (if b then 2^n else 0) = 2^n*b.toNat := by
  cases b <;> simp

theorem rowIndex_eq_rowOf (r : Fin 10 → Bool) : rowIndex r = (R0P.rowOf r).val := by
  simp only [rowIndex, R0P.rowOf, R0P.rowCode, bit_as_sum, Fin.sum_univ_succ,
    Fin.val_zero, Fin.val_succ, ite_as_mul]
  ring_nf
  rfl

theorem rowIndex_physical (b : Fin 1024) : rowIndex (PTOP.TraceModelP.physicalRow b) = b.val := by
  rw [rowIndex_eq_rowOf, PTOP.TraceReadGeometryP.row_physical]

/-- This connects a checked natural read to the unchanged witness definition. -/
theorem pre_read (l : Fin 16) (b : Fin 1024) (xs : List Nat) (v : Nat)
    (hc : columns.getD l.val [] = xs) (hr : xs.getD b.val 0 = v) :
    pre ⟨l.val,by omega⟩ (PTOP.TraceModelP.physicalRow b) = (v : F) := by
  simp only [pre, if_pos l.isLt, rowIndex_physical, hc, hr]

theorem prime_cast_zero : ((2147483647 : Nat) : F) = 0 := by
  have hp : ((2147483647 : Nat) : FieldInstance54.M31) = 0 := ZMod.natCast_self _
  have he := congrArg FieldInstanceVb.embed hp
  rw [map_natCast, map_zero] at he
  exact he

/-- A proved checker bridge for explicit cell-plus-offset quotient witnesses. -/
theorem checked_offset (cell offset value q : Nat)
    (h : cell+offset = value+q*2147483647) :
    (cell : F)+(offset : F) = (value : F) := by
  have hh := congrArg (fun n : Nat => (n : F)) h
  simpa only [Nat.cast_add, Nat.cast_mul, prime_cast_zero, mul_zero, add_zero] using hh

#print axioms rowIndex_physical
#print axioms pre_read
#print axioms checked_offset
end PTOP.Satisfier.Payment
end
