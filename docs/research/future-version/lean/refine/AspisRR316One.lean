import AspisRR316FirstCount
import AspisRR312Prover

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round316
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.RoundKSC1 AspisRR.RoundKSC2
open AspisRR.Round312 AspisRR.Round314

theorem segmentAsks_one_le {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    segmentAsks (eval H (campOrigins D (originProdNK tape C D fallback) 1 [] [])).2.2 ≤
      askReads (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D H C 0 Round168.Fixed.initial := by
  simpa [campOrigins, eval_bind, recordOrigin_eval, originProdNK, replayOrigin,
    originEval_bind, originEval, eval, segmentAsks] using
      (originSegment_first_ask_le (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D C 0 Round168.Fixed.initial H)

#print axioms segmentAsks_one_le
end AspisRR.Round316
end
