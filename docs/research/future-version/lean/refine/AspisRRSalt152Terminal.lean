import AspisRRSalt152Replay

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt152
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4 AspisRR.Round196
open OraclePortCompactDraft OraclePortSelectedDraft OraclePortBatchDraft
open AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt46
open AspisRR.RoundSalt143 AspisRR.RoundSalt145 AspisRR.RoundSalt146
open AspisRR.RoundSalt147 AspisRR.RoundSalt149 AspisRR.RoundSalt150 AspisRR.RoundSalt151

/-- The submitted Input retained for local scoring is the terminal verifier's
actual forgery, for every complete oracle and unrestricted continuation. -/
theorem end_forgery_at {Private : Type} {n : Nat} (D : OrderedData Private)
    (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    (eval H (endObservation D s m k post dec)).2.2.2.1.forgery =
      (eval H (endObservation D s m k post dec)).2.1.2.2.2 := by
  simp only [endObservation,AspisRR.experiment,localOutcome,eval_bind,
    Round87.capture_eval,eval]

/-- Accepted terminal parsed-preimage material at a selected honest coordinate.
The exclusion is the accepted-attempt opening exclusion used by round 151.
Attaching indexed missing-label provenance to this event is separate. -/
def terminalPreimage {n : Nat} (shown : ShowPlan)
    (m : Fin n) (k : Fin 8) (f : Fin 3) (i : Fin 262144)
    (e : Observation × Run) : Prop :=
  openingData shown m k f i e.1 ∧ e.2.2.2 = true ∧
  ∃ p kind pos, AspisOneTx.parseSummed e.2.2.1.forgery.stored = some p ∧
    kind < 3 ∧ pos < 22 ∧ leaf p kind pos =
      famAddr f.val (familyAt e.1.1 f).payload
        (fun j => (familyAt e.1.1 f).salts[j]?.getD 0) i.val

/-- A genuine END event maps to the old local parsed event; no statement
restricting the submitted bytes is a hypothesis. -/
theorem terminal_preimage_included {Private : Type} {n : Nat} (D : OrderedData Private)
    (shown : ShowPlan) (s : Fin (8*n) → NZ) (m : Fin n) (k : Fin 8)
    (f : Fin 3) (i : Fin 262144) (H : Bytes → State)
    (post : Reply → Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    terminalPreimage shown m k f i (eval H (endObservation D s m k post dec)).2 →
      parsedTarget shown m k f i (eval H (observationProgram D s m k post)).2 := by
  intro h
  rw [← end_observation_at D s m k H post dec]
  obtain ⟨ho,_,p,kind,pos,hp,hk,hi,eq⟩ := h
  refine ⟨ho,p,kind,pos,?_,hk,hi,eq⟩
  rw [end_forgery_at D s m k H post dec] at hp
  exact hp

#print axioms end_forgery_at
#print axioms terminal_preimage_included
end AspisRR.RoundSalt152
end
