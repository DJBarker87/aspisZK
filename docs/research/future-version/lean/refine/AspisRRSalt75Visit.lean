import AspisRRSalt75Received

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
theorem visit_received {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) (j : Nat) (a : Bytes) :
    receivedAt nodeC v.publicInput v.history v.call.privateRun j a (K a) = K a := by
  apply RoundSalt49.received nodeC K v.publicInput v.history v.call.privateRun
  · exact RoundSalt74.visit_agree nodeC D tape C dec K v hv
  · rw [RoundSalt74.visit_events D tape C dec K v hv]
    exact shifted_consistent D tape v.history K 18 _ _ v.publicInput

#print axioms visit_received

end AspisRR.RoundSalt75
end
