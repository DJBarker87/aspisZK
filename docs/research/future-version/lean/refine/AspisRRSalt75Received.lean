import AspisRRSalt74Received

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt75
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74

-- The declaration elaborates the nested campaign and stage expressions.
set_option maxRecDepth 4096 in
theorem shifted_consistent (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height k : Nat) (y : Yc) (x : Public) :
    ∀ av ∈ (appendShifted [] (stageLists D tape h K height k y)).flatMap
      (eventReads nodeC x), av.2 = K av.1 := by
  rw [appendShifted_reads]
  simp only [List.flatMap_nil, List.nil_append]
  exact RoundSalt73.stages_consistent D tape h K height k y x

#print axioms shifted_consistent


end AspisRR.RoundSalt75
end
