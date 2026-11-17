import AspisRR32ImmutableCompletion
import AspisRR32ReuseSchedule

/-! Save consistency does not itself bound a chronological opening union.
This is an interface counterexample, not a counterexample to the protocol. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round34
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisRR.Repaired AspisRR.CampaignAccounting

def savesAt (id : Repaired.CommitmentId) (root label : State) (positions : List Nat) : Repaired.CompletionTrace :=
  positions.map fun i => .save id root i label

theorem savesAt_root_unique (id : Repaired.CommitmentId) (root label : State) (positions : List Nat) :
    SavedRootUnique (savesAt id root label positions) := by
  intro other r s i j v w first second
  obtain ⟨a,_,ha⟩ := List.mem_map.mp first
  obtain ⟨b,_,hb⟩ := List.mem_map.mp second
  cases ha
  cases hb
  rfl

theorem savesAt_label_unique (id : Repaired.CommitmentId) (root label : State) (positions : List Nat) :
    SavedLabelUnique (savesAt id root label positions) := by
  intro other r s i v w first second
  obtain ⟨a,_,ha⟩ := List.mem_map.mp first
  obtain ⟨b,_,hb⟩ := List.mem_map.mp second
  cases ha
  cases hb
  rfl

/-- Every finite number of different positions can be saved while BOTH
repairs hold, even with the SAME instance id, root, and saved label. -/
theorem unique_saves_unbounded (id : Repaired.CommitmentId) (root label : State) (n : Nat) :
    SavedRootUnique (savesAt id root label (List.range n)) ∧
    SavedLabelUnique (savesAt id root label (List.range n)) ∧
    (Finset.range n).card = n :=
  ⟨savesAt_root_unique _ _ _ _, savesAt_label_unique _ _ _ _, Finset.card_range n⟩

/-- Two disjoint 22-position schedules can share the same immutable saved
instance. Their 44 folded positions pull back to 176 original positions.
Root/label uniqueness does not turn their historical union into m=88. -/
theorem two_schedules_not_m88 (id : Repaired.CommitmentId) (root label : State) :
    SavedRootUnique (savesAt id root label (List.range 44)) ∧
    SavedLabelUnique (savesAt id root label (List.range 44)) ∧
    (Finset.range 22).card = 22 ∧
    ((Finset.range 44) \ (Finset.range 22)).card = 22 ∧
    88 < (foldedPullback (Finset.range 44)).card := by
  refine ⟨savesAt_root_unique _ _ _ _, savesAt_label_unique _ _ _ _, by simp, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.range_mono (by omega))]
    simp
  · rw [Round32.folded_range]
    simp

#print axioms savesAt_root_unique
#print axioms savesAt_label_unique
#print axioms unique_saves_unbounded
#print axioms two_schedules_not_m88
#check @two_schedules_not_m88
end AspisRR.Round34
end
