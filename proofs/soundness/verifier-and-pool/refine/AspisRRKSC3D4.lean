import AspisRRKSC3Count
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC3
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts
open AspisRR.RoundKSC2 AspisRR.RoundKSW4
open AspisR33 AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

theorem campaign_boundDec (choose : RawLiteralDecoderDensity.WordChoice)
    (single : SinglePassDecAt (decoderOf choose) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hQ : Q ≤ 2^100) (hk : k ≤ 2^100)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤
      ((3/100:ℚ)*Q + (152/1000:ℚ)*k + 1/10)/(2:ℚ)^100 :=
  (campaign_countDec choose single D A k Q hadv).trans (campaignRhsNodeC_le Q k hQ hk)

/-- D4 in the unchanged count t = Q+k, conditional on lane (c). -/
theorem campaign_D4Dec (choose : RawLiteralDecoderDensity.WordChoice)
    (single : SinglePassDecAt (decoderOf choose) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hk1 : 1 ≤ k)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100 := by
  by_cases big : 2^100 ≤ Q+k
  · exact (nodeCampaignWin_le_one D A k).trans (work_ge_one Q k big)
  · have hQ : Q ≤ 2^100 := by omega
    have hk : k ≤ 2^100 := by omega
    have bound := campaign_boundDec choose single D A k Q hQ hk hadv
    have kpos : (1:ℚ) ≤ k := by exact_mod_cast hk1
    have qpos : (0:ℚ) ≤ Q := Nat.cast_nonneg _
    refine bound.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith

#print axioms campaign_boundDec
#print axioms campaign_D4Dec
end AspisRR.RoundKSC3
end
