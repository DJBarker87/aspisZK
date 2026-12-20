import E2EPortHNightChildIndex

set_option autoImplicit false

namespace AspisE2E.PortH.Night.Sha

/-- A projected occurrence is reached at exactly one original position.
The count advances for every kept element, even equal consecutive ones. -/
theorem filterMap_prefix_iff {A B : Type} (pick : A → Option B) (xs : List A)
    (round : Nat) (event : B) :
    (xs.filterMap pick)[round]? = some event ↔
    ∃! i : Nat, ∃ x, xs[i]? = some x ∧ pick x = some event ∧
      ((xs.take i).filterMap pick).length = round := by
  constructor
  · induction xs generalizing round with
    | nil => simp
    | cons hd tl ih =>
      cases h : pick hd with
      | none =>
        intro reached
        obtain ⟨i, ⟨x, atX, kept, rank⟩, unique⟩ := ih round (by simpa [h] using reached)
        refine ⟨i + 1, ⟨x, atX, kept, by simpa [h] using rank⟩, ?_⟩
        intro j hj
        obtain ⟨y, atY, keepY, rankY⟩ := hj
        cases j with
        | zero =>
          have eq : hd = y := Option.some.inj atY
          simp [← eq, h] at keepY
        | succ j =>
          have eq := unique j ⟨y, atY, keepY, by simpa [h] using rankY⟩
          exact congrArg Nat.succ eq
      | some head =>
        cases round with
        | zero =>
          intro reached
          have eq : head = event := by simpa [h] using reached
          refine ⟨0, ⟨hd, rfl, h.trans (congrArg some eq), rfl⟩, ?_⟩
          intro j hj
          obtain ⟨_, _, _, rank⟩ := hj
          cases j with
          | zero => rfl
          | succ j => simp [h] at rank
        | succ round =>
          intro reached
          obtain ⟨i, ⟨x, atX, kept, rank⟩, unique⟩ := ih round (by simpa [h] using reached)
          refine ⟨i + 1, ⟨x, atX, kept, by simp [h, rank]⟩, ?_⟩
          intro j hj
          obtain ⟨y, atY, keepY, rankY⟩ := hj
          cases j with
          | zero => simp at rankY
          | succ j =>
            have eq := unique j ⟨y, atY, keepY, by simpa [h] using rankY⟩
            exact congrArg Nat.succ eq
  · rintro ⟨i, ⟨x, atX, kept, rank⟩, _⟩
    rw [← rank]
    exact filterMap_at_prefix pick xs i x event atX kept

/-- In a chronological stream, each step can contribute one verifier
event. A direct verifier call contributes its event without charging a
Pool submission. Pool steps with no verifier event still have a position. -/
inductive StreamStep (P V : Type) where
  | pool (submission : P) (verifier : Option V)
  | direct (verifier : V)

def StreamStep.poolEntry {P V : Type} : StreamStep P V → Option P
  | .pool p _ => some p
  | .direct _ => none

def StreamStep.verifierEntry {P V : Type} : StreamStep P V → Option V
  | .pool _ v => v
  | .direct v => some v

theorem verifier_prefix_rank {P V : Type} (steps : List (StreamStep P V))
    (round : Nat) (event : V) :
    (steps.filterMap StreamStep.verifierEntry)[round]? = some event ↔
      ∃! i : Nat, ∃ step, steps[i]? = some step ∧ step.verifierEntry = some event ∧
        ((steps.take i).filterMap StreamStep.verifierEntry).length = round :=
  filterMap_prefix_iff _ _ _ _

theorem pool_prefix_rank {P V : Type} (steps : List (StreamStep P V))
    (round : Nat) (submission : P) :
    (steps.filterMap StreamStep.poolEntry)[round]? = some submission ↔
      ∃! i : Nat, ∃ step, steps[i]? = some step ∧ step.poolEntry = some submission ∧
        ((steps.take i).filterMap StreamStep.poolEntry).length = round :=
  filterMap_prefix_iff _ _ _ _

theorem verifier_prefix_example {P V : Type} (p : P) (v : V) :
    let steps := [StreamStep.pool p none, .direct v, .pool p (some v)]
    (steps.filterMap StreamStep.poolEntry)[1]? = some p ∧
    (steps.filterMap StreamStep.verifierEntry)[1]? = some v ∧
    (((steps.take 1).filterMap StreamStep.verifierEntry).length = 0) ∧
    (((steps.take 2).filterMap StreamStep.verifierEntry).length = 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms filterMap_prefix_iff
#print axioms verifier_prefix_rank
#print axioms pool_prefix_rank
#print axioms verifier_prefix_example

end AspisE2E.PortH.Night.Sha
