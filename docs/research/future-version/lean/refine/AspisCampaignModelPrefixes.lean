import AspisCampaignModelReplay

/-! Recover every causal prefix of the unchanged 40-row model from the same
completed model log. Arbitrary error verdicts and terminal reads are retained.
These results do not assert coverage of the emitted continuation. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open AspisRefine AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- A left-hand computation can be replayed from the complete bind's log. -/
theorem bind_prefix_replay {α β : Type} (p : Program Bytes State α)
    (next : α → Program Bytes State β) (H : Oracle) :
    eval (replayOracle (eval H (bind p next)).1) p = eval H p := by
  apply PinnedProgramAgreement.eval_of_trace_agreement
  intro pair hp
  have hm : pair ∈ (eval H (bind p next)).1 := by
    rw [eval_bind]
    exact List.mem_append_left _ hp
  have hq : ∃ answer, (pair.1,answer) ∈ (eval H (bind p next)).1 := ⟨pair.2,hm⟩
  unfold replayOracle
  rw [dif_pos hq]
  exact (recorded_answers _ H _ (Classical.choose_spec hq)).symm

/-- The actual model's full chronological row program, not a successful-run
projection, is reconstructed before the terminal decision. -/
theorem model_rows_replay (D : LiteralByteProtocol.Decoder)
    (input : OraclePortStoredExperimentC4.Input) (H : Oracle) :
    eval (replayOracle (SourceObservations.modelRun D input H).1)
      (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
        ⟨input.statement,[]⟩) =
    eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
      ⟨input.statement,[]⟩) := by
  exact bind_prefix_replay _ _ H

/-- Every returned prefix, including the row-26 reseed and query row, agrees.
The terminal log is used unchanged; no new reads are appended to it. -/
theorem model_transcript_replay (D : LiteralByteProtocol.Decoder)
    (input : OraclePortStoredExperimentC4.Input) (H : Oracle)
    (n : Nat) (hn : n ≤ 40) :
    AspisR33.transcriptR33 (AspisR33.pr D) input.stored
      (replayOracle (SourceObservations.modelRun D input H).1)
      input.statement input.proof n =
    AspisR33.transcriptR33 (AspisR33.pr D) input.stored H
      input.statement input.proof n := by
  have he := congrArg Prod.snd (model_rows_replay D input H)
  have value (J : Oracle) :
      (eval J (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof 40 0
        ⟨input.statement,[]⟩)).2 =
      AspisR33.transcriptR33 (AspisR33.pr D) input.stored J
        input.statement input.proof 40 :=
    congrArg Prod.snd (AspisR33.rows_eval (AspisR33.pr D) input.stored J
      input.statement input.proof 40 0)
  rw [value,value] at he
  have hr := congrArg (fun p : LiteralTranscript.Prefix => p.rounds.take n) he
  have hsum : n+(40-n)=40 := by omega
  rw [← hsum, AspisR33.transcript_take, AspisR33.transcript_take] at hr
  have hs :
      (AspisR33.transcriptR33 (AspisR33.pr D) input.stored
        (replayOracle (SourceObservations.modelRun D input H).1)
        input.statement input.proof n).statement =
      (AspisR33.transcriptR33 (AspisR33.pr D) input.stored H
        input.statement input.proof n).statement := by
    simp only [AspisR33.transcript_statement]
  generalize AspisR33.transcriptR33 (AspisR33.pr D) input.stored
    (replayOracle (SourceObservations.modelRun D input H).1)
    input.statement input.proof n = a at hs hr ⊢
  generalize AspisR33.transcriptR33 (AspisR33.pr D) input.stored H
    input.statement input.proof n = b at hs hr ⊢
  cases a
  cases b
  cases hs
  cases hr
  rfl

/-- All row challenge and next-state values are retained, including duplicated
addresses; n is a real row index, rather than a source-success assumption. -/
theorem model_row_replay (D : LiteralByteProtocol.Decoder)
    (input : OraclePortStoredExperimentC4.Input) (H : Oracle)
    (n : Nat) (hn : n < 40) :
    (eval (replayOracle (SourceObservations.modelRun D input H).1)
      (AspisR33.chainR33 (AspisR33.pr D) input.stored
        (replayOracle (SourceObservations.modelRun D input H).1)
        input.statement input.proof n).toProgram).2 =
    (eval H (AspisR33.chainR33 (AspisR33.pr D) input.stored H
      input.statement input.proof n).toProgram).2 := by
  have he := congrArg (fun p : LiteralTranscript.Prefix => p.rounds[n]?)
    (model_transcript_replay D input H 40 (by omega))
  rw [AspisR33.transcript_index D _ _ _ _ _ _ hn,
    AspisR33.transcript_index D _ _ _ _ _ _ hn] at he
  exact (Prod.mk.inj (Option.some.inj he)).2

set_option pp.fullNames true
set_option pp.universes true
#check @bind_prefix_replay
#print axioms bind_prefix_replay
#check @model_rows_replay
#print axioms model_rows_replay
#check @model_transcript_replay
#print axioms model_transcript_replay
#check @model_row_replay
#print axioms model_row_replay
end AspisCampaign.SemanticCode
end
