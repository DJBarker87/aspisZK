import AspisRR314Budget
import AspisRR312Prover

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round315
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round312 AspisRR.Round314 AspisRR.RoundKSC2

theorem segmentAsks_ne_askReads (tape : Nat → State) (D : LiteralByteProtocol.Decoder)
    (fallback : Input) (H : Bytes → State) (a : Bytes) :
    segmentAsks (eval H (campOrigins D (originProdNK tape (CampNK.ask a (fun _ => CampNK.stop)) D fallback) 0 [] [])).2.2 ≠
      askReads (Round196.sampleN tape) (Round196.callCodeN tape) Round155.tape Round155.tape
        D H (CampNK.ask a (fun _ => CampNK.stop)) 0 Round168.Fixed.initial := by
  simp [campOrigins, eval, segmentAsks, askReads]

#print axioms segmentAsks_ne_askReads
end AspisRR.Round315
end
