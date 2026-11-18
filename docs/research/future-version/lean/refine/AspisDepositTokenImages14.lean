import AspisDepositSelect14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable

def Head14 (mint authority : Array U8 32#usize) : Array U8 64#usize :=
  Array.make 64#usize (mint.val ++ authority.val) (by simp [Array.length_eq])

def MintImage14 : Array U8 82#usize :=
  Array.make 82#usize (List.replicate 45 (0#u8) ++ [1#u8] ++ List.replicate 36 (0#u8))

def ZeroSlice14 (n : Nat) (h : n ≤ Usize.max) : Slice U8 :=
  Slice.from (List.replicate n (0#u8)) (by simpa)

/-- Only short option payloads are normalized; no field computation. -/
theorem zero32_14 : vault.require_zero (ZeroSlice14 32 (by scalar_tac)) = .ok (.Ok ()) := by
  simp only [vault.require_zero,vault.require_zero_loop]
  repeat (rw [loop]; simp [vault.require_zero_loop.body,ZeroSlice14,Slice.len,Slice.index_usize,
    Usize.wrapping_add,UScalar.wrapping_add,UScalar.ofNatCore,UScalar.size])

theorem zero8_14 : vault.require_zero (ZeroSlice14 8 (by scalar_tac)) = .ok (.Ok ()) := by
  simp only [vault.require_zero,vault.require_zero_loop]
  repeat (rw [loop]; simp [vault.require_zero_loop.body,ZeroSlice14,Slice.len,Slice.index_usize,
    Usize.wrapping_add,UScalar.wrapping_add,UScalar.ofNatCore,UScalar.size])

#print axioms zero32_14
#print axioms zero8_14
end AspisRefine.BorrowFix14
end
