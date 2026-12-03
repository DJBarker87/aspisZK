import RplTaskReadback
import RplOrderedFiber

/-! A concrete coupling on a finite oracle carrier and a finite seed carrier.
Address coverage and target coverage are separate, explicit obligations. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open ManySpend.RplCoupling ManySpend.RplOrdered V1Close
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev FiniteTable (D : Finset Bytes) (C : Finset Slot) := ↥D ⊕ ↥C → State
abbrev finiteSeed (C : Finset Slot) (tr : ↥C → State) : Slot → State :=
  flatReader (finiteReader C tr)

def finiteTaskAddress (D : Finset Bytes) (C : Finset Slot) (a : Task)
    (cover : ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (tr : ↥C → State) : ↥D := ⟨taskAddress a (finiteSeed C tr), cover tr⟩

/-- Restriction to a finite domain preserves address-before-own-label. -/
theorem finiteTaskAddress_stable (D : Finset Bytes) (C : Finset Slot) (a : Task)
    (target : a.target ∈ C)
    (cover : ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (separate : a.target ∉ a.dependencies) (t : FiniteTable D C) :
    finiteTaskAddress D C a cover (seedPart (moveLabel
      (fun x => finiteTaskAddress D C a cover (seedPart x)) ⟨a.target,target⟩ t)) =
        finiteTaskAddress D C a cover (seedPart t) := by
  apply Subtype.ext
  apply Task.address_agree
  intro s hs
  have hne : s ≠ a.target := fun h => separate (h ▸ hs)
  dsimp only [finiteSeed, flatReader, finiteReader]
  split
  · rename_i hm
    exact moveLabel_seed_other
      (fun x : FiniteTable D C => finiteTaskAddress D C a cover (seedPart x))
      (⟨a.target,target⟩ : ↥C) ⟨s,hm⟩ t (fun h => hne (congrArg Subtype.val h))
  · rfl

/-- The finite local swap is an actual permutation, not an overwrite. -/
def finiteTaskPerm (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D) (a : Task)
    (target : a.target ∈ C)
    (cover : ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (separate : a.target ∉ a.dependencies) : _root_.Equiv (FiniteTable D C) (FiniteTable D C) :=
  Function.Involutive.toPerm _ (guardedMove_involutive blocked
    (fun x => finiteTaskAddress D C a cover (seedPart x)) ⟨a.target,target⟩
    (finiteTaskAddress_stable D C a target cover separate))

def finiteTaskSwap (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (tasks : List Task) (targets : ∀ a ∈ tasks, a.target ∈ C)
    (cover : ∀ a ∈ tasks, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D) :
    FiniteTable D C → FiniteTable D C :=
  reverseApply (fun a : {a // a ∈ tasks} => guardedMove blocked
    (fun x => finiteTaskAddress D C a.val (cover a.val a.property) (seedPart x))
      ⟨a.val.target, targets a.val a.property⟩) tasks.attach

theorem finiteTaskSwap_mass (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (tasks : List Task) (targets : ∀ a ∈ tasks, a.target ∈ C)
    (cover : ∀ a ∈ tasks, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (separate : ∀ a ∈ tasks, a.target ∉ a.dependencies)
    (test : FiniteTable D C → ℚ) :
    (∑ t, test (finiteTaskSwap D C blocked tasks targets cover t)) /
      Fintype.card (FiniteTable D C) = (∑ t, test t) / Fintype.card (FiniteTable D C) := by
  congr 1
  unfold finiteTaskSwap
  apply reverseApply_sum (X := FiniteTable D C) (tasks := tasks.attach)
  intro a ha f
  exact Equiv.sum_comp
    (finiteTaskPerm D C blocked a.val (targets a.val a.property)
      (cover a.val a.property) (separate a.val a.property)) f

theorem finiteTaskSwap_preserves_reads (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (tasks : List Task) (targets : ∀ a ∈ tasks, a.target ∈ C)
    (cover : ∀ a ∈ tasks, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (t : FiniteTable D C) (q : ↥D) (hq : q ∈ blocked) :
    oraclePart (finiteTaskSwap D C blocked tasks targets cover t) q = oraclePart t q := by
  apply reverseApply_preserves _ tasks.attach (fun x => oraclePart x q)
  intro a ha x
  exact guardedMove_preserves_reads blocked _ _ x q hq

end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.finiteTaskAddress_stable
#print axioms ManySpend.Rpl.finiteTaskPerm
#print axioms ManySpend.Rpl.finiteTaskSwap_mass
#print axioms ManySpend.Rpl.finiteTaskSwap_preserves_reads
