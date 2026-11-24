import AspisRRSalt108Visit

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt108
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt74 AspisRR.RoundSalt68
attribute [local irreducible] sampleR callCode

/-- One installed visit with stage, cache, consumer and distinct fixture seeds. -/
theorem joint (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input) :
    Function.Injective RoundSalt106.seeds ∧
    ∃ v ∈ RoundSalt82.visits D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec K,
      RoundSalt82.visitStages D (tapeOf (n := 1) RoundSalt106.seeds) K v ≠ [] ∧
      TableAgrees K v.history.table ∧
      RoundSalt55.WellFormedTree nodeC v.publicInput v.history v.call.privateRun := by
  refine ⟨RoundSalt106.seeds_injective, ?_⟩
  have h := visits_nonempty D (tapeOf (n := 1) RoundSalt106.seeds) dec K Pr
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ h
  exact ⟨v, hv, RoundSalt106.visit_stage_cache D _ _ dec K v hv⟩

#print axioms joint
end AspisRR.RoundSalt108
end
