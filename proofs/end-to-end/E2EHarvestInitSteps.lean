import E2EHarvestInitOccurrence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace AspisE2E.PortH.L5

open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2
open AspisRefine.Pool AspisRefine.Payment AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30
open AspisRefine.Pool.Faithful31 AspisRefine.BorrowFix6Corrected AspisRefine.State.Fold8
open AspisE2E.ForestBase AspisE2E.LeafTreeCore AspisE2E.PortH.G3 AspisE2E.PortH.M1
open AspisE2E.Assembly.DS.PortS AspisE2E.PortH


open AspisRefine.Pool.VaultConfig



open AspisRefine.BorrowFix1


open AspisE2E.PortH.L5.Sat


/-- Reads or other unchanged steps may precede or separate immediate calls.
After the last call, direct updates are unrestricted. -/
def priorAtomsUnchanged : List Execution21 → Prop
  | [] => True
  | e :: tail =>
    (isCall e = false → tail.filter isCall ≠ [] → e.pre = e.post) ∧ priorAtomsUnchanged tail

theorem thread_of_prior_atoms {steps : List Execution21} {start finish : PhysicalAccountState}
    (thread : Thread21 steps start finish) (neutral : priorAtomsUnchanged steps) :
    ∃ middle, Thread21 (steps.filter isCall) start middle := by
  induction thread with
  | nil => exact ⟨_, .nil _⟩
  | cons e es b a first rest ih =>
    obtain ⟨guard, remaining⟩ := neutral
    obtain ⟨middle, tail⟩ := ih remaining
    cases h : isCall e with
    | true =>
      rw [List.filter_cons_of_pos h]
      exact ⟨middle, .cons _ _ _ _ first tail⟩
    | false =>
      simp only [List.filter_cons, h, Bool.false_eq_true, ite_false]
      by_cases empty : es.filter isCall = []
      · rw [empty]
        exact ⟨_, .nil _⟩
      · rw [← first, guard h empty]
        exact ⟨middle, tail⟩

theorem init_children_thread {atom invoke} {ix accounts signers before after success body}
    (valid : (Execution21.call ix accounts signers before after success body).Valid atom invoke)
    (neutral : priorAtomsUnchanged (directSteps body)) :
    ∃ middle, Thread21 (directCalls22 body) before middle := by
  have h := thread_of_prior_atoms (directSteps_thread valid.2.1) neutral
  rwa [directSteps_calls, valid.2.2.1] at h

#print axioms thread_of_prior_atoms
#print axioms init_children_thread
end AspisE2E.PortH.L5
