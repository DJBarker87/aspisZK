import AspisRR324Sum

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round324
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round318 AspisRR.Round320
attribute [local instance] Classical.propDecidable

/-- The chosen node grammar is used by the recorded-word extractor too. -/
def nodeFailsAt (node : NodeAddress) (D : LiteralByteProtocol.Decoder)
    (r : RunView) (coins : HonestIdeal.Coins) : Prop :=
  (view r).2.2 = true ∧ RoundKS83.extractWords (view r).2.1.1
    (RoundKS79.wordsFromRun (Round322.childrenNode node) D (view r)) coins = none

/-- The item-29 event is definitionally the event bounded by the campaign lane. -/
theorem nodeFailsAt_item29 (D : LiteralByteProtocol.Decoder) (r : RunView)
    (coins : HonestIdeal.Coins) :
    nodeFailsAt item29Node D r coins ↔ RoundKSC2.nodeFails D r coins := Iff.rfl

/-- The node-parametric score has the same exact per-entry sum, at any decision. -/
theorem nodeFreshScore_campaign (node : NodeAddress) {n k : Nat} (tape : Nat → State)
    (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (fallback : Input) (H : Bytes → State) (coins : HonestIdeal.Coins) :
    blockFreshScore (Round321.drawn node) (nodeFailsAt node D)
      (Round272.cut (blocks node tape C D d H)) coins =
      campaignFreshCount (Round321.drawn node) (nodeFailsAt node D)
        ((entries [] (blocks node tape C D d H)).map Prod.fst)
        (eval H (RoundKS2.camp D d (prodNK node tape C D d fallback) k [] [])).2 coins := by
  unfold blockFreshScore
  rw [← Round273.prefixScore_cut]
  exact blockFreshScore_campaign (Round321.drawn node) (nodeFailsAt node D)
    node tape C D d fallback H coins

/-- A positive fresh-failure count supplies an actual failing campaign member.
The count is not identified with the campaign union indicator. -/
theorem campaignFreshCount_pos {Coins : Type} (roots : DrawsObserver SRun)
    (fails : RunView → Coins → Prop) (contexts : List (List (Invocation SRun)))
    (runs : List RunView) (coins : Coins)
    (hp : 0 < campaignFreshCount roots fails contexts runs coins) :
    ∃ r ∈ runs, fails r coins := by
  induction contexts generalizing runs with
  | nil => simp [campaignFreshCount] at hp
  | cons ctx contexts ih =>
      cases runs with
      | nil => simp [campaignFreshCount] at hp
      | cons r runs =>
          by_cases hf : freshEntry roots fails ctx r coins
          · exact ⟨r,by simp,hf.1⟩
          · have hrest : 0 < campaignFreshCount roots fails contexts runs coins := by
              simpa only [campaignFreshCount,List.zip_cons_cons,List.map_cons,List.sum_cons,
                if_neg hf,Nat.zero_add] using hp
            obtain ⟨r',hr',hf'⟩ := ih runs hrest
            exact ⟨r',List.mem_cons_of_mem r hr',hf'⟩

/-- For the actual item-29 execution a positive score reaches the bounded node event. -/
theorem item29_freshScore_event {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (coins : HonestIdeal.Coins)
    (hp : 0 < blockFreshScore (Round321.drawn item29Node) (nodeFailsAt item29Node D)
      (Round272.cut (blocks item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) H)) coins) :
    ∃ r ∈ (eval H (RoundKS2.camp D (RoundKS14.decision RoundKS14.separatedNode)
      (prodNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2,
      RoundKSC2.nodeFails D r coins := by
  rw [nodeFreshScore_campaign item29Node tape C D _ fallback H coins] at hp
  obtain ⟨r,hr,hf⟩ := campaignFreshCount_pos _ _ _ _ coins hp
  exact ⟨r,hr,(nodeFailsAt_item29 D r coins).mp hf⟩

#print axioms nodeFailsAt_item29
#print axioms nodeFreshScore_campaign
#print axioms campaignFreshCount_pos
#print axioms item29_freshScore_event
end AspisRR.Round324
end
