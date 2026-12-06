/- Authored proof script port; emitted declarations imported unchanged by reference. -/
import Aeneas

/-! Width-specific scalar lemmas; no platform-word-width assumption is used. -/
namespace PVQM31
open Aeneas Aeneas.Std

/-- Reuse the library's modular value equation to eliminate wrapping under a bound. -/
theorem u32_add_no_wrap (x y : U32) (h : x.val + y.val < 4294967296) :
    (U32.wrapping_add x y).val = x.val + y.val := by
  rw [U32.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt h

/-- Reuse the library's modular subtraction equation under an order bound. -/
theorem u32_sub_no_wrap (x y : U32) (h : y.val ≤ x.val) :
    (U32.wrapping_sub x y).val = x.val - y.val := by
  rw [U32.wrapping_sub_val_eq, UScalar.size_def]
  change (x.val + (4294967296 - y.val)) % 4294967296 = x.val - y.val
  have hx := U32.le_max x
  have hy := U32.le_max y
  have he : x.val + (4294967296 - y.val) = (x.val - y.val) + 4294967296 := by omega
  rw [he, Nat.add_mod]
  have hb : x.val - y.val < 4294967296 := by omega
  simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hb]

/-- A pure scalar lift followed by a Result bind introduces no failure. -/
theorem bind_lift {α β : Type} (x : α) (f : α → Result β) :
    Aeneas.Std.bind (Aeneas.Std.lift x) f = f x := by
  simp only [Aeneas.Std.lift, Aeneas.Std.bind_ok]

#print axioms u32_add_no_wrap
#print axioms u32_sub_no_wrap
#print axioms bind_lift
end PVQM31
