import AspisRR150Fixture
import AspisRR150Stable
import AspisRR149Fixture
import AspisRR148Violators

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round150
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment Round147
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

namespace FragmentOne
/-- Seed coin and t are the two selected coordinates. The payload coin and
the leaf answer are rest. Tape slot 0 is consumed on BOTH paths. -/
def selected (_ : Fin 4 → A) : Finset (Fin 4) := {0,2}
theorem selection_stable : StableSelection.Stable selected := by
  intro u j hj a; rfl
theorem selection_size (u : Fin 4 → A) : (selected u).card = 2 := by simp [selected]

/-- An out-of-range slot cannot pass the per-run consumption clause.
Discard mass is one, including the continuing class. -/
theorem discarded_mass (x : X) :
    mean (fun v : Fin 2 → A => if
      ((trace S (H x) (ti x v) (honest (ci x v)) (fun _ => none) 0)[2]?).map Prod.snd ≠ some true
      then (1:ℚ) else 0) = 1 := by
  have all (v : Fin 2 → A) :
      ((trace S (H x) (ti x v) (honest (ci x v)) (fun _ => none) 0)[2]?).map Prod.snd ≠ some true := by
    by_cases h : v 1 = 0 <;> simp [trace,honest,ci,ti,S,h]
  have point (v : Fin 2 → A) : (if
      ((trace S (H x) (ti x v) (honest (ci x v)) (fun _ => none) 0)[2]?).map Prod.snd ≠ some true
      then (1:ℚ) else 0) = 1 := if_pos (all v)
  exact (mean_congr point).trans (mean_const 1)

theorem discarded_rejected :
    ¬AddressOnlyWithin coins (fun (_ : X) (_ : Bool) => ({2} : Set Nat)) ci ti g S H honest := by
  intro ao
  have eq := ao.2 (fun _ => 0) (fun _ => 0) 2 (by simp)
  norm_num [trace,honest,ci,ti,S] at eq
end FragmentOne

namespace Original
open Round147.Original Round148.Original
local instance unitEquality : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
abbrev X := Round148.Original.Rest
def ci (x : X) (v : Fin 3 → A) : Unit → A := fun _ => v 0
def ti (x : X) (v : Fin 3 → A) : Nat → A := tape x.2 v
def g (_ : X) (_ : Fin 3 → A) : Unit := ()

/-- Literal ORIGINAL program, imported unchanged. This checks the new
class-local predicate at P=1, beside the old complete joint satisfier. -/
theorem address_only : AddressOnlyWithin (fun (_ : X) (_ : Unit) => coins)
    (fun (_ : X) (_ : Unit) => slots) ci ti g shared (fun x => x.1) honest :=
  offAlias_within coins slots ci ti shared (fun x => x.1) honest (fun x => address_only_off_alias x.1)
theorem count (x : X) : (classes (g x)).card ≤ 1 :=
  (Finset.card_le_univ _).trans (by decide)

def selected (_ : (Unit ⊕ Fin 9) → A) : Finset (Unit ⊕ Fin 9) :=
  {.inl (),.inr 2,.inr 4}
theorem selection_stable : StableSelection.Stable selected := by
  intro u j hj a; rfl
theorem selection_size (u : (Unit ⊕ Fin 9) → A) : (selected u).card = 3 := by simp [selected]

/-- The original operation/publication/observer fixture is not modified.
Its existing complete conjunction and exact actual/Bad masses are reused. -/
theorem masses_and_bounds :
    mean (fun c : Unit → A => mean (fun h : I → A =>
      Round146.score (HiddenEvent shared det) (Round146.actual h pre (honest c) post))) = 1/8 ∧
    Round149.mass (fun x : Round149.Space I A Unit A 9 =>
      Round146.Bad shared x.2.1 (Round141.extend 0 x.2.2) pre (honest x.1)) = 11/32 ∧
    (1/8:ℚ) ≤ 3/7+11/32 ∧ (11/32:ℚ) ≤ 3/8 ∧ (1/8:ℚ) ≤ 45/56 := by
  exact ⟨actual_mass,Round149.Original.evaluated.1,by norm_num,by norm_num,by norm_num⟩
end Original

namespace Publishing
open Round148.Violators
def ci (_ : Unit) (_ : Fin 1 → Round147.Violators.A) : Unit → Round147.Violators.A := fun _ => 0
def ti (_ : Unit) (v : Fin 1 → Round147.Violators.A) (j : Nat) := if j = 0 then v 0 else 0
theorem rejected : ¬AddressOnlyWithin
    (fun (_ : Unit) (_ : Unit) => (∅ : Set Unit))
    (fun (_ : Unit) (_ : Unit) => ({0} : Set Nat)) ci ti
    (fun (_ : Unit) (_ : Fin 1 → Round147.Violators.A) => ())
    leakShared (fun _ => leakH) leafLeak := by
  intro ao
  have rest : Round141.SameRest (∅ : Set Unit) ({0} : Set Nat)
      (ci () (fun _ => 0)) (ci () (fun _ => 1)) (ti () (fun _ => 0)) (ti () (fun _ => 1)) := by
    constructor
    · intros; rfl
    · intro j hj; have ne : j ≠ 0 := by simpa using hj
      simp [ti,ne]
  have eq := (ao.1 () (fun _ => 0) (fun _ => 1) rfl rest
    (leak_safe (ci () (fun _ => 0)) (ti () (fun _ => 0)))
    (leak_safe (ci () (fun _ => 1)) (ti () (fun _ => 1)))).1
  norm_num [leak_run,ti] at eq
end Publishing

#print axioms FragmentOne.selection_stable
#print axioms FragmentOne.selection_size
#print axioms FragmentOne.discarded_mass
#print axioms FragmentOne.discarded_rejected
#print axioms Original.address_only
#print axioms Original.count
#print axioms Original.selection_stable
#print axioms Original.selection_size
#print axioms Original.masses_and_bounds
#print axioms Publishing.rejected
#print axioms Round148.Original.joint_satisfier
#print axioms Round148.Violators.leaf_answer_mass
end AspisRR.Round150
