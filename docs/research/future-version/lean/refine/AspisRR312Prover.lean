import AspisRR312Segment
import AspisRR297Prover
import AspisRRKSC2OriginCampaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round312
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.Round297 AspisRR.RoundKSC2

def originProdNK {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) : OriginAdv :=
  fun L verdicts => bindOrigin (replayOrigin L
    (originSegment (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D C 0 Round168.Fixed.initial verdicts.length))
    fun o => .done (o.getD fallback)

theorem erase_originProdNK {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    eraseAdv (originProdNK tape C D fallback) = prodNK tape C D fallback := by
  funext L verdicts
  simp only [eraseAdv, originProdNK, erase_bindOrigin, erase_replayOrigin,
    erase_originSegment, eraseOrigin, prodNK]

#print axioms erase_originProdNK
end AspisRR.Round312
end
