import R2LEffectsPublicAddress

noncomputable section
namespace PTOP.R2L
open Aeneas Aeneas.Std Result
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open Classical PVSim.Prelude
set_option autoImplicit false

/-- Reify an oracle-free native Result step. A non-returning step keeps its
original failure/divergence and emits no oracle occurrence. -/
def resultProgram {A B : Type} (step : Result A)
    (next : A → Program Bytes State (Result B)) : Program Bytes State (Result B) :=
  if returned : ∃ a, step = ok a then next (Classical.choose returned)
  else .done (Aeneas.Std.bind step (fun _ => Result.div))

/-- Successful reification selects exactly the returned value. -/
theorem result_program_ok {A B : Type} (a : A)
    (next : A → Program Bytes State (Result B)) :
    resultProgram (ok a) next = next a := by
  unfold resultProgram
  rw [dif_pos ⟨a,rfl⟩]
  have eq := Classical.choose_spec (show ∃ value, (ok a : Result A) = ok value from ⟨a,rfl⟩)
  exact congrArg next (Result.ok_injective eq).symm

/-- Reification preserves the entire native Result, not only returned values.
The callback may make adaptive and repeated oracle queries. -/
theorem result_program_eval {A B : Type} (step : Result A)
    (next : A → Program Bytes State (Result B)) (oracle : Hash) :
    (eval oracle (resultProgram step next)).2 =
      Aeneas.Std.bind step (fun a => (eval oracle (next a)).2) := by
  rcases ledger_result_cases step with ⟨a,h⟩ | ⟨error,h⟩ | h
  · rw [h,result_program_ok,bind_ok]
  · simp [resultProgram,h,eval]
  · simp [resultProgram,h,eval]

/-- Every oracle-free failure or divergence stops the prefix without asking a
query. This does not erase queries made by earlier Program nodes. -/
theorem result_program_no_return {A B : Type} (step : Result A)
    (next : A → Program Bytes State (Result B)) (oracle : Hash)
    (notReturned : ¬ ∃ a, step = ok a) :
    (eval oracle (resultProgram step next)).1 = [] := by
  simp only [resultProgram,dif_neg notReturned,eval]

end PTOP.R2L
end
