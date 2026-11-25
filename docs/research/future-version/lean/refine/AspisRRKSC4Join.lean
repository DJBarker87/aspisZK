import AspisRRKS117Assembly
import AspisRRKSC3Node

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC4
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 DecodedFirstReadUnionBound OraclePortStoredExperimentC4 OraclePortStoredAdmissionC4
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts
open AspisCharge40 AspisRowStarts40 AspisR33
open AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS14
open AspisRR.RoundKSC2 AspisRR.RoundKSW4

open AspisRR.RoundKSC3

/-- Compose adjacent decoding ranges without changing their pointwise premises. -/
theorem decodes_ranges_join (dec : AspisRows40.Starts.BDec) (iv : State)
    (lo mid hi : Nat) (left : DecodesRowsDecAt dec iv lo mid)
    (right : DecodesRowsDecAt dec iv mid hi) : DecodesRowsDecAt dec iv lo hi := by
  intro D P H Q
  dsimp only
  intro ha budget hc hb n a hlo hhi hf
  by_cases hn : n < mid
  · exact left D P H Q ha budget hc hb n a hlo hn hf
  · exact right D P H Q ha budget hc hb n a (by omega) hhi hf

theorem single_pass_of_ranges (dec : AspisRows40.Starts.BDec) (iv : State)
    (early : DecodesRowsDecAt dec iv 0 31)
    (query : DecodesRowsDecAt dec iv 31 33)
    (late : DecodesRowsDecAt dec iv 33 40) : SinglePassDecAt dec iv :=
  AspisRR.RoundKS117.single_pass_of_decodes dec iv
    (decodes_ranges_join dec iv 0 33 40
      (decodes_ranges_join dec iv 0 31 33 early query) late)

/-- The D4 campaign needs only the three decoding ranges and the stated budgets. -/
theorem campaign_final_of_ranges
    (early : DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 0 31)
    (query : DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 31 33)
    (late : DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 33 40)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hk1 : 1 ≤ k)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100 :=
  campaign_D4NodeDec AspisRR.RoundKS23.node
    (single_pass_of_ranges NodeDec _ early query late) D A k Q hk1 hadv

theorem campaign_coefficients_of_ranges
    (early : DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 0 31)
    (query : DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 31 33)
    (late : DecodesRowsDecAt NodeDec SelectedTranscriptParams.params.iv 33 40)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hQ : Q ≤ 2^100) (hk : k ≤ 2^100)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤
      ((3/100:ℚ)*Q + (152/1000:ℚ)*k + 1/10)/(2:ℚ)^100 :=
  campaign_boundNodeDec AspisRR.RoundKS23.node
    (single_pass_of_ranges NodeDec _ early query late) D A k Q hQ hk hadv

#print axioms decodes_ranges_join
#print axioms single_pass_of_ranges
#print axioms campaign_final_of_ranges
#print axioms campaign_coefficients_of_ranges
end AspisRR.RoundKSC4
end
