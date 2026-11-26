import AspisRR325Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round325
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round324
attribute [local instance] Classical.propDecidable

/-- Exact count identity for executable frame recovery at this node, including duplicate submissions. -/
theorem recordedFreshScore_campaign (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (coins : HonestIdeal.Coins) :
    blockFreshScore (Round321.drawn node) (recordedFails node)
      (Round272.cut (blocks node tape C D d H)) coins =
      campaignFreshCount (Round321.drawn node) (recordedFails node)
        ((entries [] (blocks node tape C D d H)).map Prod.fst)
        (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2 coins := by
  unfold blockFreshScore
  rw [← Round273.prefixScore_cut]
  exact blockFreshScore_campaign (Round321.drawn node) (recordedFails node)
    node tape C D d fallback H coins

/-- Fresh-count positivity reaches the bounded event without replacing the count by an indicator. -/
theorem recordedFresh_campaign (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (fallback : Input)
    (H : Bytes → State) (coins : HonestIdeal.Coins)
    (hp : 0 < blockFreshScore (Round321.drawn node) (recordedFails node)
      (Round272.cut (blocks node tape C D (RoundKS14.decision (Round322.childrenNode node)) H)) coins) :
    ∃ r ∈ (eval H (RoundKS2.camp D (RoundKS14.decision (Round322.childrenNode node))
      (prodNK node tape C D (RoundKS14.decision (Round322.childrenNode node)) fallback) k [] [])).2,
      nodeFailsAt node D r coins := by
  rw [recordedFreshScore_campaign node tape C D _ fallback H coins] at hp
  obtain ⟨r,hr,hf⟩ := campaignFreshCount_pos _ _ _ _ coins hp
  exact ⟨r,hr,(campaign_recordedFails node (Round322.childrenNode node) D _ k H r hr coins).mp hf⟩

def freshKMass (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision) : ℚ :=
  lazyMean (erase (genNK node tape C D d)) emptyTable (fun r =>
    mean (fun coins : HonestIdeal.Coins => if 0 < blockFreshScore
      (Round321.drawn node) (recordedFails node)
      (Round272.cut (blocks node tape C D d (OracleProgramReplay.oracleOf r.1))) coins then 1 else 0))

/-- Freshness is integrated under the actual genNK law, on the same shared oracle and coins. -/
theorem item29_fresh_campaign_mass {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    freshKMass item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) ≤
      RoundKSC2.nodeCampaignWin D (prodNK item29Node tape C D
        (RoundKS14.decision RoundKS14.separatedNode) fallback) k := by
  unfold freshKMass RoundKSC2.nodeCampaignWin RoundKSC2.nodeCampMass
  apply OracleProgramLawExt.lazyMean_le_of_eval
  intro H
  rw [blocks_replay]
  apply mean_mono
  intro coins
  have inclusion := recordedFresh_campaign item29Node tape C D fallback H coins
  change (0 < blockFreshScore (Round321.drawn item29Node) (recordedFails item29Node)
    (Round272.cut (blocks item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) H)) coins) →
    ∃ r ∈ (eval H (RoundKS2.camp D (RoundKS14.decision RoundKS14.separatedNode)
      (prodNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2,
      RoundKSC2.nodeFails D r coins at inclusion
  unfold AspisV8R19.CausalFirstHitUnionBound.indicator
  split <;> split <;> simp_all

#print axioms recordedFreshScore_campaign
#print axioms recordedFresh_campaign
#print axioms item29_fresh_campaign_mass
end AspisRR.Round325
end
