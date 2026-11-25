import AspisRRKSC3D4
import AspisRRKSC3Split

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC3
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40 AspisR33
open AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS14
open AspisRR.RoundKSC2 AspisRR.RoundKSW4

/-- Both branches use exactly the same node-parameterised chooser. -/
theorem NodeDecOf_eq (node : BinMerkle32Path.Children → Bytes) :
    NodeDecOf node = decoderOf (AspisRR.RoundKS95.choose node) := rfl

theorem NodeDecOf_old : NodeDecOf BinMerkle32Path.nodeInput = AspisRows40.FinalStarts.decFinal := by
  rw [NodeDecOf_eq]
  have hc : AspisRR.RoundKS95.choose BinMerkle32Path.nodeInput = LiteralTableWordChoiceBin.choose := by
    funext a T P m
    exact AspisRR.RoundKS95.choose_old a T P m
  rw [hc]
  exact decoder_old

theorem NodeDecOf_pass_weightDec (node : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (input : Input) (H : Bytes → State) (T : Table Bytes State) :
    decoderFirstWeight (NodeDecOf node) charge40 T
      (eval H (HitMass.verifier D (decision separatedNode) input)).1 ≤ verifierCharge40 :=
  pass_weightDec (AspisRR.RoundKS95.choose node) D input H T

theorem NodeDecOf_expectedDec (node : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (input : Input) (T : Table Bytes State) :
    AspisRR.RoundKS7.expW (NodeDecOf node) charge40 (HitMass.verifier D (decision separatedNode) input) T ≤ verifierCharge40 :=
  nodeC_expectedDec (AspisRR.RoundKS95.choose node) D input T

theorem NodeDecOf_hit_massDec (node : BinMerkle32Path.Children → Bytes)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    lazyMean (camp D (decision separatedNode) A k [] []) emptyTable
      (fun v => indicator (hitsChain3 (NodeDecOf node) (classifier40 AspisOneTx.decodePairS) emptyTable v.1)) ≤
      (Q:ℚ)*capMax + (k:ℚ)*verifierCharge40 :=
  nodeC_hit_massDec (AspisRR.RoundKS95.choose node) D A k Q hadv

theorem campaign_countNodeDec (node : BinMerkle32Path.Children → Bytes)
    (single : SinglePassDecAt (NodeDecOf node) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ campaignRhsNodeC Q k :=
  campaign_countDec (AspisRR.RoundKS95.choose node) single D A k Q hadv

theorem campaign_boundNodeDec (node : BinMerkle32Path.Children → Bytes)
    (single : SinglePassDecAt (NodeDecOf node) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hQ : Q ≤ 2^100) (hk : k ≤ 2^100)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((3/100:ℚ)*Q + (152/1000:ℚ)*k + 1/10)/(2:ℚ)^100 :=
  campaign_boundDec (AspisRR.RoundKS95.choose node) single D A k Q hQ hk hadv

theorem campaign_D4NodeDec (node : BinMerkle32Path.Children → Bytes)
    (single : SinglePassDecAt (NodeDecOf node) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hk1 : 1 ≤ k)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100 :=
  campaign_D4Dec (AspisRR.RoundKS95.choose node) single D A k Q hk1 hadv

theorem campaign_splitNodeDec (node : BinMerkle32Path.Children → Bytes)
    (single : SinglePassDecAt (NodeDecOf node) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Q Z : Nat)
    (readBudget : ∀ H : Bytes → State, advReads D (decision separatedNode) (eraseAdv A) H k [] [] ≤ Q)
    (askBudget : ∀ H : Bytes → State, segmentAsks (eval H (campOrigins D A k [] [])).2.2 ≤ Z) :
    nodeCampaignWin D (eraseAdv A) k ≤
      (Z:ℚ)*capMax + (k:ℚ)*verifierCharge40 + routeMassDec (NodeDecOf node) D A k +
      (6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
        BinCombinedMerkleCollision.kappa (Q+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126 :=
  campaign_splitDec (AspisRR.RoundKS95.choose node) single D A k Q Z readBudget askBudget

#print axioms NodeDecOf_eq
#print axioms NodeDecOf_old
#print axioms NodeDecOf_pass_weightDec
#print axioms NodeDecOf_expectedDec
#print axioms NodeDecOf_hit_massDec
#print axioms campaign_countNodeDec
#print axioms campaign_boundNodeDec
#print axioms campaign_D4NodeDec
#print axioms campaign_splitNodeDec
end AspisRR.RoundKSC3
end
