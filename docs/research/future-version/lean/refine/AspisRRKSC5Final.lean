import AspisRRKSH6Join
import AspisRRKSC3Node

/-! Final model campaign at the item-29 node grammar and protocol IV. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC5
open FS FS2 R0C.V3 AspisV8PairedCommitment
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisPerStep.RowStarts AspisCharge40 AspisRowStarts40
open AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS14
open AspisRR.RoundKSC2 AspisRR.RoundKSC3 AspisRR.RoundKSW4

abbrev iv0 : State := SelectedTranscriptParams.params.iv

/-- The corrected classifier's single-pass statement, without a decoding premise. -/
theorem single_pass_final : SinglePassDecAt NodeDec iv0 :=
  AspisRR.RoundKS117.single_pass_NodeDec iv0 AspisRR.RoundKSH6.decodes_rows_all_iv0

/-- D4 for every adaptive campaign; only the submission and read-count budgets remain. -/
theorem campaign_D4_final
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hk1 : 1 ≤ k)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100 :=
  campaign_D4NodeDec AspisRR.RoundKS23.node single_pass_final D A k Q hk1 hadv

theorem campaign_bound_final
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hQ : Q ≤ 2^100) (hk : k ≤ 2^100)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤
      ((3/100:ℚ)*Q + (152/1000:ℚ)*k + 1/10)/(2:ℚ)^100 :=
  campaign_boundNodeDec AspisRR.RoundKS23.node single_pass_final D A k Q hQ hk hadv

/-- Five separately counted terms, with the existing campaign read envelope. -/
theorem campaign_count_final
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤
      6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
      BinCombinedMerkleCollision.kappa (Q+(k+1)*1111) +
      (Q:ℚ)*capMax + (k:ℚ)*verifierCharge40 + (k:ℚ)/(2:ℚ)^126 :=
  campaign_countNodeDec AspisRR.RoundKS23.node single_pass_final D A k Q hadv

/-- Ask positions alone pay capMax; honest-call segments retain their exact route mass. -/
theorem campaign_split_final
    (D : LiteralByteProtocol.Decoder) (A : OriginAdv) (k Q Z : Nat)
    (readBudget : ∀ H : Bytes → State, advReads D (decision separatedNode) (eraseAdv A) H k [] [] ≤ Q)
    (askBudget : ∀ H : Bytes → State, segmentAsks (eval H (campOrigins D A k [] [])).2.2 ≤ Z) :
    nodeCampaignWin D (eraseAdv A) k ≤
      (Z:ℚ)*capMax + (k:ℚ)*verifierCharge40 + routeMassDec NodeDec D A k +
      (6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
        BinCombinedMerkleCollision.kappa (Q+(k+1)*1111)) + (k:ℚ)/(2:ℚ)^126 :=
  campaign_splitNodeDec AspisRR.RoundKS23.node single_pass_final D A k Q Z readBudget askBudget

#print axioms single_pass_final
#print axioms campaign_D4_final
#print axioms campaign_bound_final
#print axioms campaign_count_final
#print axioms campaign_split_final
end AspisRR.RoundKSC5
end
