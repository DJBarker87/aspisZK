import AspisAcceptanceJoin
import AspisDigTransport
import AspisR33Correspondence

/-! The plan-2.1 decision conclusion implies the unchanged R33 verifier
acceptance. The literal row-33 identity follows from the causal runner. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Join
open FS FS2
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisR1 OraclePortCompactDraft OraclePortSelectedDraft OraclePortStoredDecisionDraftC4
open OraclePortStoredExperimentC4

/-- No endpoint or additional arithmetic assumption is needed for this model bridge. -/
theorem details_to_model (D : LiteralByteProtocol.Decoder) (X : LiteralByteProtocol.Extractor)
    (pub : LiteralTranscript.Public) (b : Bytes) (parsed : Parsed) (H : Bytes → State)
    (h : let tr := Messages.transcript D X pub b parsed H 40
      OraclePortAdmission.Guard (AspisOneTx.take33 tr) ∧ tr.rounds.length = 40 ∧ ∃ p q i,
        AspisOneTx.parseReachedS b tr = some p ∧
        queries (AspisOneTx.take33 tr) = some q ∧
        (eval H (AspisOneTx.verifyMergedAll p q)).2 = true ∧
        input p q (AspisOneTx.take33 tr) = some i ∧
        AspisOneTx.verifyS (typedRows p q tr) i = true) :
    Transport.ModelAccepts D H { stored := b, statement := pub, proof := Messages.msgsOf D X pub b parsed H } := by
  obtain ⟨hg,hlen,p,q,i,hp,hq,hm,hi,hs⟩ := h
  unfold Transport.ModelAccepts AspisR33.HitMass.verifier
  rw [AspisR33.Decision.verifier_eval]
  dsimp only
  rw [AspisR33.Correspondence.decision_eq]
  change (eval H (AspisOneTx.dV_aspis b (Messages.transcript D X pub b parsed H 40) _)).2 = true
  have guard : OraclePortAdmission.Guard (AspisOneTx.take33 (Messages.transcript D X pub b parsed H 40)) ∧
      (Messages.transcript D X pub b parsed H 40).rounds.length = 40 := ⟨hg,hlen⟩
  simp only [AspisOneTx.dV_aspis, if_pos guard, hp, hq, eval_bind,
    AspisOneTx.arithmeticS, hi, eval, hm, hs, Bool.and_self]

/-- Erased equality away from the ignored slot 33 is sufficient. This allows
R-BIND's proof carrier to retain its word annotations. -/
theorem model_accepts_off33 (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (a b : Input) (stored : a.stored = b.stored) (pub : a.statement = b.statement)
    (same : ∀ j, j ≠ 33 → LiteralTranscript.erase (a.proof j) = LiteralTranscript.erase (b.proof j)) :
    Transport.ModelAccepts D H a ↔ Transport.ModelAccepts D H b := by
  let mid : LiteralByteProtocol.Proof := fun j => if j = 33 then b.proof j else a.proof j
  have off : ∀ j, j ≠ 33 → a.proof j = mid j := by
    intro j hj; simp only [mid, if_neg hj]
  have erased : ∀ j, LiteralTranscript.erase (mid j) = LiteralTranscript.erase (b.proof j) := by
    intro j; by_cases hj : j = 33
    · simp only [mid, if_pos hj]
    · simp only [mid, if_neg hj, same j hj]
  unfold Transport.ModelAccepts AspisR33.HitMass.verifier
  rw [AspisR33.Decision.verifier_ignore33 D _ _ _ a.proof mid off,
    Transport.verifier_erasure D _ _ b.proof mid erased, stored, pub]

#print axioms details_to_model
#print axioms model_accepts_off33
end AspisRefine.Join
end
