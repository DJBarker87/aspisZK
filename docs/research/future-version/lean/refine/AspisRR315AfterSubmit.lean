import AspisRR315Counterexample

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round315
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round312 AspisRR.Round314
open AspisRR.RoundKSC1 AspisRR.RoundKSC2

theorem segmentAsks_ne_askReads_after_submit (tape : Nat → State)
    (D : LiteralByteProtocol.Decoder) (inp fallback : Input) (H : Bytes → State) (a : Bytes) :
    segmentAsks (eval H (campOrigins D
      (originProdNK tape (CampNK.submit (.done inp) (fun _ => CampNK.ask a (fun _ => CampNK.stop))) D fallback)
      1 [] [])).2.2 ≠
    askReads (Round196.sampleN tape) (Round196.callCodeN tape) Round155.tape Round155.tape
      D H (CampNK.submit (.done inp) (fun _ => CampNK.ask a (fun _ => CampNK.stop)))
      0 Round168.Fixed.initial := by
  simp [campOrigins, eval_bind, recordOrigin_eval, originProdNK, replayOrigin,
    originSegment, track, markOrigin, bindOrigin, originEval, eval, segmentAsks, askCount,
    askReads]

#print axioms segmentAsks_ne_askReads_after_submit
end AspisRR.Round315
end
