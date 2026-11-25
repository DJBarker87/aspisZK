import AspisPrivacyCertificate63_67g

noncomputable section
open Classical
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open PVSim PVSim.Causal PVSim.Prelude
attribute [local instance] Classical.propDecidable Classical.decEq
attribute [local irreducible] prefixRun7
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-- Turning off the final public check prevents publication without changing
any oracle read or restricting keys. This is a concrete input construction. -/
def noPublishInput67 {C D : Type} (s : CallInputs21 C D) : CallInputs21 C D :=
  {s with publicCheck := fun _ => false}

theorem preludeFailure_no_publication67 (why : Rejection) (pub : Publication) :
    preludeFailure21 why ≠ .published pub := by
  cases why <;> intro impossible_added <;> cases impossible_added

theorem semanticFailure_no_publication67 (why : Semantic.Stop) (pub : Publication) :
    semanticFailure21 why ≠ .published pub := by
  cases why with
  | prelude why => exact preludeFailure_no_publication67 why pub
  | helper err => cases err <;> intro impossible_added <;> cases impossible_added
  | padding => intro impossible_added; cases impossible_added
  | helperLength => intro impossible_added; cases impossible_added
  | helperSum => intro impossible_added; cases impossible_added

/-- Pure outcome core. ADDED pass_added names an ordinary input callback. -/
theorem finish_no_publication67 {C D : Type} (s : CallInputs21 C D)
    (d : AttemptData) (padding : Semantic.Padding) (rs : List (Bytes × State)) (o : Result6)
    (pass_added : ∀ challenges, s.publicCheck challenges = false) (pub : Publication) :
    (finishAttempt21 s d padding rs o).outcome ≠ .published pub := by
  simp only [finishAttempt21,postQuery21]
  (repeat' split) <;> first
    | exact preludeFailure_no_publication67 _ pub
    | exact semanticFailure_no_publication67 _ pub
    | simp_all [pass_added]

theorem attempt_no_publication67 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (k : Nat) (store : Store) (pass_added : ∀ challenges, s.publicCheck challenges = false)
    (pub : Publication) :
    (eval H (attemptCode21 s k store)).2.outcome ≠ .published pub := by
  simp only [attemptCode21,eval_bind,record_eval,eval]
  exact finish_no_publication67 s _ _ _ _ pass_added pub

/-- Complete native call has no publication at this input, on every oracle. -/
theorem call_no_publication67 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (pass_added : ∀ challenges, s.publicCheck challenges = false) :
    ∀ (n k : Nat) (store : Store) (attempt : Nat) (pub : Publication),
      (eval H (callCode21 s n k store)).2.outcome ≠ .published attempt pub := by
  intro n
  induction n with
  | zero => intro k store attempt pub impossible_added; cases impossible_added
  | succ n ih =>
    intro k store attempt pub
    simp only [callCode21,eval_bind,record_eval]
    cases outcome_added : (eval H (attemptCode21 s k store)).2.outcome with
    | refused why =>
      simpa only [eval_bind,eval,List.append_nil,prependAttempt21] using
        ih (k+1) (eval H (attemptCode21 s k store)).2.store attempt pub
    | terminal why =>
      simp only [eval,terminalCall21,terminalOutcome21,outcome_added]
      intro impossible_added
      cases impossible_added
    | published p => exact False.elim (attempt_no_publication67 H s k store pass_added p outcome_added)

#print axioms preludeFailure_no_publication67
#print axioms semanticFailure_no_publication67
#print axioms finish_no_publication67
#print axioms attempt_no_publication67
#print axioms call_no_publication67
end PTOP.AspisPrivacyCertificate62
