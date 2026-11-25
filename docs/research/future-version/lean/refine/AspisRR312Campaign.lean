import AspisRR312Prover

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round312
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round297 AspisRR.RoundKSC2 AspisRR.RoundKS2 AspisRR.RoundKS14

theorem origin_campaign_projection {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (m : Nat) (L : List (Bytes × State)) (h : List (Input × Bool)) :
    ((eval H (campOrigins D (originProdNK tape C D fallback) m L h)).1,
      (eval H (campOrigins D (originProdNK tape C D fallback) m L h)).2.1) =
      eval H (camp D (decision separatedNode) (prodNK tape C D fallback) m L h) := by
  rw [← erase_originProdNK tape C D fallback]
  exact campOrigins_projection D (originProdNK tape C D fallback) H m L h

#print axioms origin_campaign_projection
end AspisRR.Round312
end
