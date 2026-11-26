import AspisRR318HonestRoute
import AspisRRKSC5Final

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


open AspisRR.RoundKSC3 AspisRR.RoundKSW4 AspisRR.RoundKS14
open AspisPerStep.RowStarts AspisRowStarts40

/-- Instantiate the final split theorem with the concrete separated origin prover.
The exact route mass remains in the conclusion; this is not RR_end_NK. -/
theorem campaign_split_NK_separated {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q Q_H : Nat)
    (askBudget : AdvBudgetNKAt C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t)
    (readBudget : ∀ H : Bytes → State,
      RoundKS4.advReads D (decision separatedNode)
        (prodNKAt (Round196.extTape t) C D (decision separatedNode) fallback) H k [] [] ≤ Q) :
    RoundKSC2.nodeCampaignWin D
      (prodNKAt (Round196.extTape t) C D (decision separatedNode) fallback) k ≤
      (Q_H:ℚ)*capMax + (k:ℚ)*verifierCharge40 +
      routeMassDec NodeDec D
        (originProdNKAt (Round196.extTape t) C D (decision separatedNode) fallback) k +
      (6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
        BinCombinedMerkleCollision.kappa (Q+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126 := by
  have hb : ∀ H : Bytes → State,
      RoundKS4.advReads D (decision separatedNode)
        (eraseAdv (originProdNKAt (Round196.extTape t) C D (decision separatedNode) fallback))
          H k [] [] ≤ Q := by
    simpa only [erase_originProdNKAt] using readBudget
  have result := RoundKSC5.campaign_split_final D
    (originProdNKAt (Round196.extTape t) C D (decision separatedNode) fallback) k Q Q_H hb
    (fun H => segmentAsks_separated_budget C D fallback Q_H askBudget t ht H)
  simpa only [erase_originProdNKAt] using result

#print axioms campaign_split_NK_separated
end AspisRR.Round318
end
