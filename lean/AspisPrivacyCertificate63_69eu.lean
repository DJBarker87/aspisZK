import AspisPrivacyCertificate63_69ex

noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeSeparation36sP
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.OracleProgramOps
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] attempt33

/-- One retry step with its ACTUAL native store. No comparison, branch,
length, Good or success premise is added. -/
theorem call_labelled_step69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (n k : Nat) (st : Store) :
    (eval (nativeLabelHash36s H) (call33 s (n+1) k st)).1 =
      (eval (nativeLabelHash36s H) (attempt33 s k st)).1 ++
        match (eval H (attemptCode21 s k st)).2.outcome with
        | .refused _ => (eval (nativeLabelHash36s H)
            (call33 s n (k+1) (eval H (attemptCode21 s k st)).2.store)).1
        | _ => [] := by
  have result_added := labelled_attempt_result69 H s k st
  simp only [call33,eval_bind,eval_record33_36s]
  rw [result_added]
  cases outcome_added : (eval H (attemptCode21 s k st)).2.outcome <;>
    simp only [eval_bind_done_reads69,eval,List.append_nil]

/-- A refusal tag retains its exact refusal reason. No execution premise. -/
theorem pathClass_refused_iff69 (o : AttemptOutcome21) (why : Refusal21) :
    pathClass21 o = .inl why ↔ o = .refused why := by
  cases o <;> simp only [pathClass21,Sum.inl.injEq,reduceCtorEq,AttemptOutcome21.refused.injEq]

/-- The first attempt is a literal prefix of every positive-fuel call. -/
theorem call_head_segment69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (n k : Nat) (st : Store) :
    ∃ after, (eval (nativeLabelHash36s H) (call33 s (n+1) k st)).1 =
      (eval (nativeLabelHash36s H) (attempt33 s k st)).1 ++ after := by
  rw [call_labelled_step69]
  exact ⟨_,rfl⟩

#print axioms call_labelled_step69
#print axioms pathClass_refused_iff69
#print axioms call_head_segment69
end PTOP.AspisPrivacyCertificate62
