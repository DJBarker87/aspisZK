import Mathlib.Data.Fintype.Defs

/-! A finite enumeration is unique, although typeclass synthesis can construct
definitionally different values using different decidable equality instances. -/
namespace ManySpend.RplFiniteInstance
set_option autoImplicit false

theorem transport {X : Type} (i j : Fintype X) (P : Fintype X → Prop) (h : P i) : P j := by
  have same : i = j := Subsingleton.elim _ _
  cases same
  exact h
end ManySpend.RplFiniteInstance
#print axioms ManySpend.RplFiniteInstance.transport
