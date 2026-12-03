import Mathlib.Algebra.BigOperators.Field
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Functor
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-! An address-stable coordinate swap is an involution of a uniform table. -/
namespace ManySpend.RplCoupling
open scoped BigOperators
set_option autoImplicit false
noncomputable section
open Classical

def swapCoordinate {I A : Type} (i j : I) (t : I → A) : I → A :=
  fun k => t (Equiv.swap i j k)

theorem swapCoordinate_involutive {I A : Type} (i j : I) :
    Function.Involutive (swapCoordinate (A := A) i j) := by
  intro t
  funext k
  simp [swapCoordinate]

def moveLabel {Q C A : Type} (address : (Q ⊕ C → A) → Q) (c : C)
    (t : Q ⊕ C → A) : Q ⊕ C → A :=
  swapCoordinate (Sum.inl (address t)) (Sum.inr c) t

theorem moveLabel_involutive {Q C A : Type} (address : (Q ⊕ C → A) → Q) (c : C)
    (stable : ∀ t, address (moveLabel address c t) = address t) :
    Function.Involutive (moveLabel address c) := by
  intro t
  unfold moveLabel at stable ⊢
  rw [stable]
  exact swapCoordinate_involutive _ _ t

theorem moveLabel_mass {Q C A : Type} [Fintype Q] [Fintype C] [Fintype A]
    (address : (Q ⊕ C → A) → Q) (c : C)
    (stable : ∀ t, address (moveLabel address c t) = address t)
    (test : (Q ⊕ C → A) → ℚ) :
    (∑ t, test (moveLabel address c t)) / Fintype.card (Q ⊕ C → A) =
      (∑ t, test t) / Fintype.card (Q ⊕ C → A) := by
  congr 1
  exact Equiv.sum_comp (Function.Involutive.toPerm _ (moveLabel_involutive address c stable)) test

/-- The label is installed at the selected oracle coordinate. -/
theorem moveLabel_oracle {Q C A : Type} (address : (Q ⊕ C → A) → Q) (c : C) (t : Q ⊕ C → A) :
    moveLabel address c t (Sum.inl (address t)) = t (Sum.inr c) := by
  simp [moveLabel, swapCoordinate]

/-- The old oracle answer is retained in the label coordinate, making the map
reversible rather than destructive overwriting. -/
theorem moveLabel_seed {Q C A : Type} (address : (Q ⊕ C → A) → Q) (c : C) (t : Q ⊕ C → A) :
    moveLabel address c t (Sum.inr c) = t (Sum.inl (address t)) := by
  simp [moveLabel, swapCoordinate]

theorem moveLabel_other {Q C A : Type} (address : (Q ⊕ C → A) → Q) (c : C)
    (t : Q ⊕ C → A) (q : Q) (h : q ≠ address t) :
    moveLabel address c t (Sum.inl q) = t (Sum.inl q) := by
  simp [moveLabel, swapCoordinate, Equiv.swap_apply_of_ne_of_ne, h]

/-- Skip addresses already read (or patched); the frozen set is not changed. -/
def guardedMove {Q C A : Type} (blocked : Finset Q)
    (address : (Q ⊕ C → A) → Q) (c : C) (t : Q ⊕ C → A) : Q ⊕ C → A :=
  if address t ∈ blocked then t else moveLabel address c t

theorem guardedMove_involutive {Q C A : Type} (blocked : Finset Q)
    (address : (Q ⊕ C → A) → Q) (c : C)
    (stable : ∀ t, address (moveLabel address c t) = address t) :
    Function.Involutive (guardedMove blocked address c) := by
  intro t
  by_cases ht : address t ∈ blocked
  · simp [guardedMove, ht]
  · simp only [guardedMove, if_neg ht, stable, if_neg ht]
    exact moveLabel_involutive address c stable t

theorem guardedMove_preserves_reads {Q C A : Type} (blocked : Finset Q)
    (address : (Q ⊕ C → A) → Q) (c : C) (t : Q ⊕ C → A)
    (q : Q) (hq : q ∈ blocked) :
    guardedMove blocked address c t (Sum.inl q) = t (Sum.inl q) := by
  by_cases ht : address t ∈ blocked
  · simp [guardedMove, ht]
  · simp only [guardedMove, if_neg ht]
    exact moveLabel_other address c t q (fun h => ht (h ▸ hq))

theorem guardedMove_mass {Q C A : Type} [Fintype Q] [Fintype C] [Fintype A]
    (blocked : Finset Q) (address : (Q ⊕ C → A) → Q) (c : C)
    (stable : ∀ t, address (moveLabel address c t) = address t)
    (test : (Q ⊕ C → A) → ℚ) :
    (∑ t, test (guardedMove blocked address c t)) / Fintype.card (Q ⊕ C → A) =
      (∑ t, test t) / Fintype.card (Q ⊕ C → A) := by
  congr 1
  exact Equiv.sum_comp (Function.Involutive.toPerm _ (guardedMove_involutive blocked address c stable)) test

end
end ManySpend.RplCoupling
#print axioms ManySpend.RplCoupling.swapCoordinate_involutive
#print axioms ManySpend.RplCoupling.moveLabel_involutive
#print axioms ManySpend.RplCoupling.moveLabel_mass

#print axioms ManySpend.RplCoupling.moveLabel_oracle
#print axioms ManySpend.RplCoupling.moveLabel_seed
#print axioms ManySpend.RplCoupling.moveLabel_other

#print axioms ManySpend.RplCoupling.guardedMove_involutive
#print axioms ManySpend.RplCoupling.guardedMove_preserves_reads
#print axioms ManySpend.RplCoupling.guardedMove_mass
