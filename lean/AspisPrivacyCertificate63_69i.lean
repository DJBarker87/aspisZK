import AspisPrivacyCertificate63_69h

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096

/-- Only the native terminal tag or published attempt survives this shape. -/
def callShape69 : CallOutcome21 → Terminal21 ⊕ Option Nat
  | .terminal tag => .inl tag
  | .published k _ => .inr (some k)
  | _ => .inr none

def patternShape69 {n : Nat} (start : Nat) : CallPattern21 n → Terminal21 ⊕ Option Nat
  | .inl _ => .inr none
  | .inr ⟨j,_,.inl tag⟩ => .inl tag
  | .inr ⟨j,_,.inr _⟩ => .inr (some (start+j.val))

def attemptShape69 (start : Nat) : AttemptOutcome21 → Terminal21 ⊕ Option Nat
  | .refused _ => .inr none
  | .terminal tag => .inl tag
  | .published _ => .inr (some start)

/-- Scalar outcome core: no structure projection or retry recursion. -/
theorem terminalOutcome_shape69 (start : Nat) (o : AttemptOutcome21) :
    callShape69 (terminalOutcome21 start o) = attemptShape69 start o := by
  cases o <;> rfl

/-- Pure terminal-call projection, isolated from the retry induction. -/
theorem terminalCall_shape69 (start : Nat) (rs : List (Bytes × State)) (r : AttemptResult21) :
    callShape69 (terminalCall21 start rs r).outcome =
      match r.outcome with
      | .refused _ => .inr none
      | .terminal tag => .inl tag
      | .published _ => .inr (some start) :=
  terminalOutcome_shape69 start r.outcome

/-- General original-call shape identity, with no success, Good or tape
premise. The class fixes terminal tags and the published attempt index. -/
theorem call_shape_pattern69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (fuel start : Nat) (store : Store) :
    callShape69 (callAnswers21 H s fuel start store).2.outcome =
      patternShape69 start (evaluatedPattern21 H s fuel start store) := by
  induction fuel generalizing start store with
  | zero => rfl
  | succ n ih =>
    simp only [callAnswers21,evaluatedPattern21]
    cases outcome_added : (attemptAnswers21 H s start store).2.outcome with
    | refused why =>
      have tail_added := ih (start+1) (attemptAnswers21 H s start store).2.store
      cases pattern_added : evaluatedPattern21 H s n (start+1)
          (attemptAnswers21 H s start store).2.store with
      | inl f => simpa only [pattern_added,prependAttempt21,patternShape69] using tail_added
      | inr rest =>
        obtain ⟨j,f,last⟩ := rest
        cases last with
        | inl tag => simpa only [pattern_added,prependAttempt21,patternShape69] using tail_added
        | inr unit =>
          simpa only [pattern_added,prependAttempt21,patternShape69,Fin.val_succ,Nat.add_assoc,Nat.add_comm 1] using tail_added
    | terminal tag => simp only [terminalCall_shape69,outcome_added,patternShape69]
    | published pub => simp only [terminalCall_shape69,outcome_added,patternShape69,Fin.val_zero,Nat.add_zero]

#print axioms terminalOutcome_shape69
#print axioms terminalCall_shape69
#print axioms call_shape_pattern69
end PTOP.AspisPrivacyCertificate62
