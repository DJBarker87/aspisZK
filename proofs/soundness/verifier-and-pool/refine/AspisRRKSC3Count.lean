import AspisRRKSC3Pointwise
import AspisRRKSC3Hit
import AspisRRKSC2D4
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

theorem campaign_countDec (choose : RawLiteralDecoderDensity.WordChoice)
    (single : SinglePassDecAt (decoderOf choose) SelectedTranscriptParams.params.iv)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ campaignRhsNodeC Q k := by
  have budget := budget_of_adv_nodeC D A k Q hadv
  have hm := AspisRR.RoundKS85.collision_masses separatedNode D A k (Q+k*1111) budget
  have hh := nodeC_hit_massDec choose D A k Q hadv
  have hp : nodeCampaignWin D A k ≤
      lazyMean (camp D (decision separatedNode) A k [] []) emptyTable
        (fun v => indicator (targetEvent SelectedTranscriptParams.params.iv (Q+k*1111+1111) v.1) +
          indicator (combinedEvent SelectedTranscriptParams.params.iv (Q+k*1111+1111) v) +
          indicator (classifierEventDec (decoderOf choose) v.1) + (k:ℚ)/(2:ℚ)^126) :=
    AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _ (fun H =>
      camp_pointwiseDec (decoderOf choose) SelectedTranscriptParams.params.iv single D A k (Q+k*1111) budget H)
  rw [lazyMean_add, lazyMean_add, lazyMean_add, lazyMean_const] at hp
  have ne : Q+k*1111+1111 = Q+(k+1)*1111 := by omega
  have denom : (256^32:ℚ) = (2:ℚ)^256 := by norm_num
  rw [ne, denom] at hm
  rw [ne] at hp
  unfold campaignRhsNodeC
  dsimp only
  linarith [hm.1,hm.2]

#print axioms campaign_countDec
end AspisRR.RoundKSC3
end
