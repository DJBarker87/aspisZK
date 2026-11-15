import AspisR33CheckedAcceptance
import AspisR33IgnoredSlot

/-! R33 phase 2b acceptance endpoint, model only. Deployed packed
`verify_hooked`, two-fold schedule; `verify_with_certificate` and one-fold
variant excluded. No first-read follow or security bound is established. -/
set_option autoImplicit false
noncomputable section
namespace AspisR33
open FS FS2
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open AspisOneTx AspisFuture.StageD
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
attribute [local irreducible] transcriptR33

/-- Accepted NEW executions supply their own parsed p, ordered q, input i and
exact row-33 literal message. No submitted-slot validity or oracle-query premise. -/
theorem accepted_run_pair33 (D : LiteralByteProtocol.Decoder) (s : Bytes) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof)
    (accepted : (eval H (Decision.verifier D s (dV_aspisR33 s) pub pf)).2 = true) :
    let T := transcriptR33 (pr D) s H pub pf 40
    ∃ p q i c,
      parseReachedS s (LiteralTranscript.erasePrefix T) = some p ∧
      queries (take33 (LiteralTranscript.erasePrefix T)) = some q ∧
      input p q (take33 (LiteralTranscript.erasePrefix T)) = some i ∧
      T.rounds[33]? = some (claimsMessage (i.data.p1.eval i.data.alpha1)
        (rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
          (QueryResidualBridge.values i.data q)), c) ∧
      decodePairS (claimsMessage (i.data.p1.eval i.data.alpha1)
        (rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
          (QueryResidualBridge.values i.data q))) =
        some (i.data.p1.eval i.data.alpha1,
          rhs2Of LiteralOpeningView.eK (SelectedChallengeMap.rhoOf i.rho)
            (QueryResidualBridge.values i.data q)) := by
  rw [Decision.verifier_eval] at accepted
  obtain ⟨_, _, p, q, i, hp, hq, _, hi, _⟩ := accepted_detailsSR33 _ _ _ H accepted
  obtain ⟨c, hc⟩ := accepted_derived33 D s H pub pf p q i hp hq hi
  exact ⟨p, q, i, c, hp, hq, hi, hc, decodePairS_claimsMessage _ _⟩

#print axioms accepted_run_pair33
end AspisR33
end
