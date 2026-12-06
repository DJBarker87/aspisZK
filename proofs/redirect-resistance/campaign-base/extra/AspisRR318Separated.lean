import AspisRR318Boundaries

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round318
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.Round312 AspisRR.Round314 AspisRR.Round315

open AspisRR.Round316




open AspisRR.Round317 (campOriginsAt campOriginsAt_separated)

/-- Ask positions of the final separated campaign are bounded by the structural execution count. -/
theorem segmentAsks_separated_le {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    segmentAsks (eval H (campOrigins D
      (originProdNKAt tape C D (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2.2 ≤
      askReadsAt (Round196.sampleN tape) (Round196.callCodeN tape)
        Round155.tape Round155.tape D (RoundKS14.decision RoundKS14.separatedNode)
        H C 0 Round168.Fixed.initial := by
  rw [← campOriginsAt_separated]
  exact segmentAsks_matched_leAt tape C D _ fallback H

/-- Z ≤ Q_H at the final decision, with only its ask-read budget. -/
theorem segmentAsks_separated_budget {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNKAt C D (RoundKS14.decision RoundKS14.separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t) (H : Bytes → State) :
    segmentAsks (eval H (campOrigins D
      (originProdNKAt (Round196.extTape t) C D (RoundKS14.decision RoundKS14.separatedNode) fallback)
      k [] [])).2.2 ≤ Q_H :=
  (segmentAsks_separated_le (Round196.extTape t) C D fallback H).trans (budget t ht H)

#print axioms segmentAsks_separated_le
#print axioms segmentAsks_separated_budget
end AspisRR.Round318
end
