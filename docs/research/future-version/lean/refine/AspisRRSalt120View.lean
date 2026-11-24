import AspisRRSalt107Joint
import AspisRRSalt117Window

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt120
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
attribute [local instance] Classical.propDecidable

/-- Queries and answers received by the fixed submission program.  In the
round 107 one-call campaign the continuation discards the honest reply. -/
def submissionView (K : Bytes → State) (Pr : Program Bytes State Input) :
    List (Bytes × State) := (eval K Pr).1

/-- The deterministic submission is fixed by its query-and-answer view. -/
theorem submission_fixed (Pr : Program Bytes State Input) (K L : Bytes → State)
    (same : submissionView K Pr = submissionView L Pr) :
    (eval K Pr).2 = (eval L Pr).2 := by
  induction Pr with
  | done i => rfl
  | ask a k ih =>
    have eq : K a = L a := by
      have h := congrArg List.head? same
      simpa [submissionView, eval] using h
    have tails : submissionView K (k (K a)) = submissionView L (k (K a)) := by
      have h := congrArg List.tail same
      simpa [submissionView, eval, eq] using h
    simpa [eval, eq] using ih (K a) tails

/-- Same-instance visibility alone does not exclude an oracle answer from a
submission view.  The empty invocation list is a structural counterexample,
not an assertion that this is an installed one-call observation. -/
theorem shown_absence_does_not_exclude_query (id : CommitmentId) (K : Bytes → State)
    (address : Bytes) (input : Input) :
    K address ∉ Round132.shownFor [] id ∧
      K address ∈ (submissionView K (.ask address (fun _ => .done input))).map Prod.snd := by
  constructor
  · rw [Round132.mem_shownFor]
    simp [Round59.KnownLabel]
  · simp [submissionView, eval]

/-- Once a view has fixed a byte string, the independent-label estimate is
pointwise in that view.  This does not prove independence in the game. -/
theorem fixed_view_windows {V : Type} (choose : V → Bytes) (view : V) (B : Nat) :
    mean (fun labels : Fin B → State =>
      if ∃ i, Round56.SuppliedLabel (choose view) (labels i) then (1:ℚ) else 0) ≤
      (((choose view).length - 31 : Nat) : ℚ) * B / (2:ℚ)^256 :=
  RoundSalt117.fixed_stored_windows B (choose view)

#print axioms shown_absence_does_not_exclude_query
#print axioms submission_fixed
#print axioms fixed_view_windows
end AspisRR.RoundSalt120
end
