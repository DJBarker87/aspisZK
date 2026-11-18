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

/-- Symbolic scan: a zero slice stays zero, without unfolding a concrete
iterator graph. The increasing index is bounded by the slice width. -/
theorem zero_scan14 (bytes : Slice U8) (zero : ∀ b ∈ bytes.val, b = 0#u8)
    (i : Usize) (bound : i.val ≤ bytes.val.length) :
    vault.require_zero_loop bytes false i = .ok false := by
  unfold vault.require_zero_loop
  rw [loop]
  simp only [vault.require_zero_loop.body, Bool.false_eq_true, ite_false]
  by_cases hi : i < Slice.len bytes
  · rw [if_pos hi]
    have idx : i.val < bytes.val.length := by simpa only [UScalar.lt_equiv,Slice.len_val] using hi
    have read : Slice.index_usize bytes i = .ok (0#u8) := by
      simp only [Slice.index_usize,idx,↓reduceDIte]
      congr 1
      exact zero _ (List.getElem_mem idx)
    rw [read]
    simp only [bind_ok,lift,ne_eq,decide_eq_false_iff_not,not_true_eq_false,decide_false]
    have next : (Usize.wrapping_add i (1#usize)).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq]
      apply Nat.mod_eq_of_lt
      have width := bytes.property
      scalar_tac
    change vault.require_zero_loop bytes false (Usize.wrapping_add i (1#usize)) = .ok false
    exact zero_scan14 bytes zero _ (by rw [next]; omega)
  · simp [hi]
termination_by bytes.val.length - i.val
decreasing_by
  have width := bytes.property
  simp_wf
  rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]
  simp only [UScalar.ofNatCore_val_eq]
  omega

theorem zero_slice14 (n : Nat) (h : n ≤ Usize.max) :
    vault.require_zero (ZeroSlice14 n h) = .ok (.Ok ()) := by
  have scan := zero_scan14 (ZeroSlice14 n h) (by simp [ZeroSlice14]) (0#usize) (by simp)
  simp [vault.require_zero,scan]

#print axioms zero_scan14
#print axioms zero_slice14
end AspisRefine.BorrowFix14
end
