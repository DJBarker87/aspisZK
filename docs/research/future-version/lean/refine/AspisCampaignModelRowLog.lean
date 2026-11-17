import AspisCampaignModelCausal

/-! Recover an individual row's ENTIRE ordered log from the same completed
model run, rather than only its decoded challenge and next state. -/
set_option autoImplicit false
noncomputable section
namespace AspisCampaign.SemanticCode
open AspisRefine AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- Includes raw squeeze bytes, duplicate reads and row 26's reseed. -/
theorem model_chain_log_covered (D : LiteralByteProtocol.Decoder)
    (input : OraclePortStoredExperimentC4.Input) (H : Oracle)
    (n : Nat) (hn : n < 40) :
    ∀ pair ∈ (eval H (AspisR33.chainR33 (AspisR33.pr D) input.stored H
      input.statement input.proof n).toProgram).1,
      pair ∈ (SourceObservations.modelRun D input H).1 := by
  intro pair hp
  have rows := congrArg Prod.fst (AspisR33.rows_eval (AspisR33.pr D)
    input.stored H input.statement input.proof 40 0)
  change (eval H (AspisR33.rowsR33 (AspisR33.pr D) input.stored input.proof
    40 0 ⟨input.statement,[]⟩)).1 =
      ((List.range' 0 40).map (fun j => (eval H (AspisR33.chainR33 (AspisR33.pr D)
        input.stored H input.statement input.proof j).toProgram).1)).flatten at rows
  have hm : pair ∈ (eval H (AspisR33.rowsR33 (AspisR33.pr D)
      input.stored input.proof 40 0 ⟨input.statement,[]⟩)).1 := by
    rw [rows]
    apply List.mem_flatten.mpr
    refine ⟨_,List.mem_map.mpr ⟨n,?_,rfl⟩,hp⟩
    simpa using (show n ∈ List.range 40 from List.mem_range.mpr hn)
  unfold SourceObservations.modelRun AspisR33.HitMass.verifier AspisR33.Decision.verifier
  rw [eval_bind]
  exact List.mem_append_left _ hm

/-- Replay of the same individual model row preserves its entire log and
its result, including raw bytes that a decoded challenge alone would lose. -/
theorem model_chain_log_replay (D : LiteralByteProtocol.Decoder)
    (input : OraclePortStoredExperimentC4.Input) (H : Oracle)
    (n : Nat) (hn : n < 40) :
    eval (replayOracle (SourceObservations.modelRun D input H).1)
      (AspisR33.chainR33 (AspisR33.pr D) input.stored H
        input.statement input.proof n).toProgram =
    eval H (AspisR33.chainR33 (AspisR33.pr D) input.stored H
      input.statement input.proof n).toProgram := by
  apply PinnedProgramAgreement.eval_of_trace_agreement
  intro pair hp
  have hm := model_chain_log_covered D input H n hn pair hp
  rw [model_recorded_answer D input H pair.1 ⟨pair.2,hm⟩]

set_option pp.fullNames true
set_option pp.universes true
#check @model_chain_log_covered
#print axioms model_chain_log_covered
#check @model_chain_log_replay
#print axioms model_chain_log_replay
end AspisCampaign.SemanticCode
end
