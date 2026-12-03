import RplCoordinateSwap
import RplOrderedCore

/-! Instantiate reverse composition with actual guarded coordinate swaps.
The complete table is a finite oracle carrier plus finite seed coordinates.
No probability or traversal premise is silently discharged here. -/
namespace ManySpend.RplCoupling
open ManySpend.RplOrdered
open scoped BigOperators
set_option autoImplicit false
noncomputable section
open Classical

variable {T Q C A : Type}

def seedPart (t : Q ⊕ C → A) : C → A := fun c => t (.inr c)
def oraclePart (t : Q ⊕ C → A) : Q → A := fun q => t (.inl q)

theorem moveLabel_seed_other (address : (Q ⊕ C → A) → Q) (c d : C)
    (t : Q ⊕ C → A) (h : d ≠ c) :
    moveLabel address c t (.inr d) = t (.inr d) := by
  simp [moveLabel, swapCoordinate, Equiv.swap_apply_of_ne_of_ne, h]

def orderedStep (blocked : Finset Q) (target : T → C)
    (address : T → (C → A) → Q) (a : T) : (Q ⊕ C → A) → (Q ⊕ C → A) :=
  guardedMove blocked (fun t => address a (seedPart t)) (target a)

def orderedSwap (blocked : Finset Q) (target : T → C)
    (address : T → (C → A) → Q) (tasks : List T) :
    (Q ⊕ C → A) → (Q ⊕ C → A) :=
  reverseApply (orderedStep blocked target address) tasks

theorem orderedStep_seed_other (blocked : Finset Q) (target : T → C)
    (address : T → (C → A) → Q) (a : T) (t : Q ⊕ C → A) (c : C)
    (h : c ≠ target a) :
    seedPart (orderedStep blocked target address a t) c = seedPart t c := by
  unfold orderedStep guardedMove
  split
  · rfl
  · exact moveLabel_seed_other _ _ _ _ h

theorem orderedStep_oracle_other (blocked : Finset Q) (target : T → C)
    (address : T → (C → A) → Q) (a : T) (t : Q ⊕ C → A) (q : Q)
    (h : q ≠ address a (seedPart t)) :
    oraclePart (orderedStep blocked target address a t) q = oraclePart t q := by
  unfold orderedStep guardedMove
  split
  · rfl
  · exact moveLabel_other _ _ _ _ h

theorem orderedStep_install (blocked : Finset Q) (target : T → C)
    (address : T → (C → A) → Q) (a : T) (t : Q ⊕ C → A)
    (h : address a (seedPart t) ∉ blocked) :
    oraclePart (orderedStep blocked target address a t) (address a (seedPart t)) =
      seedPart t (target a) := by
  simp only [orderedStep, guardedMove, if_neg h]
  exact moveLabel_oracle _ _ _

theorem orderedSwap_preserves_reads (blocked : Finset Q) (target : T → C)
    (address : T → (C → A) → Q) (tasks : List T) (t : Q ⊕ C → A)
    (q : Q) (hq : q ∈ blocked) :
    oraclePart (orderedSwap blocked target address tasks t) q = oraclePart t q := by
  apply reverseApply_preserves (orderedStep blocked target address) tasks (fun x => oraclePart x q)
  intro a _ x
  exact guardedMove_preserves_reads blocked (fun t => address a (seedPart t)) (target a) x q hq

/-- Each local map is an involution; their ordered composition need not be. -/
theorem orderedSwap_mass [Fintype Q] [Fintype C] [Fintype A]
    (blocked : Finset Q) (target : T → C) (address : T → (C → A) → Q)
    (tasks : List T) (ordered : Triangular target address tasks)
    (test : (Q ⊕ C → A) → ℚ) :
    (∑ t, test (orderedSwap blocked target address tasks t)) / Fintype.card (Q ⊕ C → A) =
      (∑ t, test t) / Fintype.card (Q ⊕ C → A) := by
  congr 1
  apply reverseApply_sum
  intro a ha f
  have stable : ∀ t : Q ⊕ C → A,
      address a (seedPart (moveLabel (fun x => address a (seedPart x)) (target a) t)) =
        address a (seedPart t) := by
    intro t
    apply ordered.own a ha
    intro c hc
    exact moveLabel_seed_other _ _ _ _ hc
  exact Equiv.sum_comp
    (Function.Involutive.toPerm _ (guardedMove_involutive blocked _ (target a) stable)) f

theorem orderedSwap_install (blocked : Finset Q) (target : T → C)
    (address : T → (C → A) → Q) (tasks : List T) (t : Q ⊕ C → A)
    (ordered : Triangular target address tasks)
    (unique : (tasks.map target).Nodup)
    (distinct : (tasks.map (fun a => address a (seedPart t))).Nodup)
    (fresh : ∀ a ∈ tasks, address a (seedPart t) ∉ blocked) :
    ∀ a ∈ tasks, oraclePart (orderedSwap blocked target address tasks t)
      (address a (seedPart t)) = seedPart t (target a) :=
  reverseApply_install (orderedStep blocked target address) target address seedPart oraclePart
    (fun q => q ∈ blocked) (orderedStep_seed_other blocked target address)
    (orderedStep_oracle_other blocked target address) (orderedStep_install blocked target address)
    tasks t ordered unique distinct fresh

/-- Forward oracle reads recover the original seed, not just its distribution. -/
theorem orderedSwap_readback (blocked : Finset Q) (target : T → C)
    (address : T → (C → A) → Q) (tasks : List T) (t : Q ⊕ C → A)
    (ordered : Triangular target address tasks)
    (unique : (tasks.map target).Nodup)
    (distinct : (tasks.map (fun a => address a (seedPart t))).Nodup)
    (fresh : ∀ a ∈ tasks, address a (seedPart t) ∉ blocked) :
    readback target address (oraclePart (orderedSwap blocked target address tasks t)) tasks
      (seedPart (orderedSwap blocked target address tasks t)) = seedPart t := by
  apply readback_reconstruct target address _ tasks _ _ ordered
  · exact reverseApply_outside _ _ _ (orderedStep_seed_other blocked target address) tasks t
  · exact orderedSwap_install blocked target address tasks t ordered unique distinct fresh

end
end ManySpend.RplCoupling
#print axioms ManySpend.RplCoupling.moveLabel_seed_other
#print axioms ManySpend.RplCoupling.orderedStep_seed_other
#print axioms ManySpend.RplCoupling.orderedStep_oracle_other
#print axioms ManySpend.RplCoupling.orderedStep_install
#print axioms ManySpend.RplCoupling.orderedSwap_preserves_reads
#print axioms ManySpend.RplCoupling.orderedSwap_mass
#print axioms ManySpend.RplCoupling.orderedSwap_install
#print axioms ManySpend.RplCoupling.orderedSwap_readback
