import I3SelectorsReadback
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase

theorem list_default_ge {T : Type} [Inhabited T] (xs : List T) (i : Nat) (hi : xs.length≤ i) :
    xs[i]! =default := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      change xs[i]! =default
      exact ih i (by simp only [List.length_cons] at hi; omega)

theorem array_default_ge {T : Type} [Inhabited T] {n : Usize} (a : Array T n) (i : Nat) (hi : n.val≤ i) :
    a[i]! =default := by
  rw [Array.getElem!_Nat_eq]
  exact list_default_ge a.val i (by rw [a.property]; exact hi)

theorem absQM31_default : absQM31 (default : aspis_core.field.QM31)=0 := by
  ext <;> rfl

#print axioms list_default_ge
#print axioms array_default_ge
#print axioms absQM31_default
end I3
