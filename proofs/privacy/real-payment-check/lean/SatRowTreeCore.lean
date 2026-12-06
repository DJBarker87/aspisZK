import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

namespace PTOP.Satisfier
set_option autoImplicit false

/-- Balanced source data. A cell lookup follows ten branches, independently
of the size of the complete exported trace. -/
inductive RowTree (A : Type) : Nat → Type where
  | leaf : A → RowTree A 0
  | node {n : Nat} : RowTree A n → RowTree A n → RowTree A (n+1)

namespace RowTree
variable {A : Type}

def lookup : {n : Nat} → RowTree A n → Fin (2^n) → A
  | 0, .leaf a, _ => a
  | n+1, .node left right, i =>
    if h : i.val < 2^n then lookup left ⟨i.val,h⟩
    else lookup right ⟨i.val-2^n,by
      have hi := i.isLt
      simp only [Nat.pow_succ] at hi
      omega⟩

theorem lookup_leaf (a : A) (i : Fin (2^0)) : lookup (.leaf a) i = a := rfl

theorem lookup_left {n : Nat} (left right : RowTree A n) (i : Fin (2^n)) :
    lookup (.node left right) ⟨i.val,by
      have hi := i.isLt
      simp only [Nat.pow_succ]
      omega⟩ = lookup left i := by
  simp only [lookup, dif_pos i.isLt]

theorem lookup_right {n : Nat} (left right : RowTree A n) (i : Fin (2^n)) :
    lookup (.node left right) ⟨2^n+i.val,by
      have hi := i.isLt
      simp only [Nat.pow_succ]
      omega⟩ = lookup right i := by
  have h : ¬2^n+i.val < 2^n := by omega
  simp only [lookup, dif_neg h, Nat.add_sub_cancel_left]

#print axioms lookup_left
#print axioms lookup_right
end RowTree
end PTOP.Satisfier
