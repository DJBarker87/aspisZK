import AspisMasterRead64

/-! Boolean conversion and indexed byte update/read. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix64
open Aeneas Aeneas.Std AspisX2

def decodeBool64 (byte : U8) : Option Bool :=
  if byte = 0#u8 then some false else if byte = 1#u8 then some true else none

theorem bool_byte64 (b : Bool) :
    decodeBool64 (core.convert.num.FromU8Bool.from b) = some b := by
  cases b <;> rfl

theorem byte_update_read64 {n : Usize} (bytes : Array U8 n) (offset : Usize)
    (bound : offset.val < n.val) (byte : U8) :
    Array.update bytes offset byte = .ok (Aeneas.Std.Array.set bytes offset byte) ∧
    Slice.index_usize (Array.to_slice (Aeneas.Std.Array.set bytes offset byte)) offset = .ok byte := by
  constructor
  · simp [Array.update,bound]
    rfl
  · simp [Slice.index_usize,Array.to_slice,Array.set_val_eq,bound]

#print axioms bool_byte64
#print axioms byte_update_read64
end AspisRefine.BorrowFix64
end
