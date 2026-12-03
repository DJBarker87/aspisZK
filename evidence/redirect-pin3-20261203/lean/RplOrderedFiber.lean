import RplOrderedSwap
import RplFiberCore

/-! The ordered coupling remains a permutation when its task list is chosen
by data preserved by every local swap. This is the finite law glue needed
before choosing the published attempt's tree/salt fibre. -/
namespace ManySpend.RplCoupling
open ManySpend.RplOrdered
open scoped BigOperators
noncomputable section
open Classical
set_option autoImplicit false
variable {T Q C A K : Type}

/-- An individual guarded step, as a permutation. -/
def orderedStepPerm (blocked : Finset Q) (target : T → C)
    (address : T → (C → A) → Q) (tasks : List T)
    (ordered : Triangular target address tasks) (a : T) (ha : a ∈ tasks) :
    (Q ⊕ C → A) ≃ (Q ⊕ C → A) :=
  Function.Involutive.toPerm _ (guardedMove_involutive blocked
    (fun t => address a (seedPart t)) (target a) (by
      intro t
      apply ordered.own a ha
      intro c hc
      exact moveLabel_seed_other _ _ _ _ hc))

/-- The reverse composition has the original forward composition as inverse. -/
def orderedPerm (blocked : Finset Q) (target : T → C)
    (address : T → (C → A) → Q) :
    (tasks : List T) → Triangular target address tasks →
      (Q ⊕ C → A) ≃ (Q ⊕ C → A)
  | [], _ => Equiv.refl _
  | a :: rest, ordered =>
      (orderedPerm blocked target address rest ordered.2).trans
        (orderedStepPerm blocked target address (a :: rest) ordered a (by simp))

theorem orderedPerm_apply (blocked : Finset Q) (target : T → C)
    (address : T → (C → A) → Q) (tasks : List T)
    (ordered : Triangular target address tasks) (t : Q ⊕ C → A) :
    orderedPerm blocked target address tasks ordered t =
      orderedSwap blocked target address tasks t := by
  induction tasks with
  | nil => rfl
  | cons a rest ih =>
    change orderedStep blocked target address a
      (orderedPerm blocked target address rest ordered.2 t) =
      orderedStep blocked target address a (orderedSwap blocked target address rest t)
    rw [ih ordered.2]

/-- The selected list may depend on the table, provided every candidate list
preserves the selection data. No independence of that data is assumed. -/
def selectedSwap (blocked : Finset Q) (target : T → C)
    (address : T → (C → A) → Q) (key : (Q ⊕ C → A) → K) (tasks : K → List T)
    (t : Q ⊕ C → A) : Q ⊕ C → A :=
  orderedSwap blocked target address (tasks (key t)) t

theorem selectedSwap_mass [Fintype Q] [Fintype C] [Fintype A]
    (blocked : Finset Q) (target : T → C) (address : T → (C → A) → Q)
    (key : (Q ⊕ C → A) → K) (tasks : K → List T)
    (ordered : ∀ k, Triangular target address (tasks k))
    (keep : ∀ k a, a ∈ tasks k → ∀ t,
      key (orderedStep blocked target address a t) = key t)
    (test : (Q ⊕ C → A) → ℚ) :
    (∑ t, test (selectedSwap blocked target address key tasks t)) /
      Fintype.card (Q ⊕ C → A) =
      (∑ t, test t) / Fintype.card (Q ⊕ C → A) := by
  congr 1
  have kept (k : K) (t : Q ⊕ C → A) :
      key (orderedPerm blocked target address (tasks k) (ordered k) t) = key t := by
    rw [orderedPerm_apply]
    exact reverseApply_preserves _ (tasks k) key (keep k) t
  simpa only [orderedPerm_apply, selectedSwap] using ManySpend.RplFiber.glue_sum key
    (fun k => orderedPerm blocked target address (tasks k) (ordered k)) kept test

end
end ManySpend.RplCoupling
#print axioms ManySpend.RplCoupling.orderedStepPerm
#print axioms ManySpend.RplCoupling.orderedPerm
#print axioms ManySpend.RplCoupling.orderedPerm_apply
#print axioms ManySpend.RplCoupling.selectedSwap_mass
