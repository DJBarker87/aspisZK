import AspisRRKSC2Count
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundKSC2
open FS FS2 R0C.V3
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.AdaptiveFirstReadLaw AspisV8R19.CausalFirstHitUnionBound
open AspisR1 OraclePortStoredExperimentC4
open AspisCharge40 AspisRowStarts40 AspisPerStep.RowStarts
open AspisR33 AspisRR.RoundKS2 AspisRR.RoundKS4 AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

theorem campaignRhsNodeC_le (Q k : Nat) (hQ : Q ≤ 2^100)
    (hk : k ≤ 2^100) :
    campaignRhsNodeC Q k ≤ ((3 / 100 : ℚ) * Q + (152 / 1000 : ℚ) * k + 1 / 10) / 2^100 := by
  have hq0 : (0:ℚ) ≤ Q := Nat.cast_nonneg _
  have hk0 : (0:ℚ) ≤ k := Nat.cast_nonneg _
  have hq : (Q:ℚ) ≤ 2^100 := by exact_mod_cast hQ
  have hkk : (k:ℚ) ≤ 2^100 := by exact_mod_cast hk
  have hc := AspisNumeric.capMax_le_tight
  unfold campaignRhsNodeC BinCombinedMerkleCollision.kappa
  dsimp only
  push_cast
  have hx0 : (0:ℚ) ≤ (Q:ℚ) + ((k:ℚ) + 1) * 1111 := by positivity
  have hx1 : (Q:ℚ) + ((k:ℚ) + 1) * 1111 ≤ 2^111 := by
    have : (2:ℚ)^111 = 2048 * 2^100 := by norm_num
    rw [this]
    nlinarith
  have hxx : ((Q:ℚ) + ((k:ℚ) + 1) * 1111)^2 ≤ ((Q:ℚ) + ((k:ℚ) + 1) * 1111) * 2^111 := by
    nlinarith
  have hkap : 12 * ((Q:ℚ) + ((k:ℚ) + 1) * 1111)^2 / (256^32 : ℚ) ≤
      ((Q:ℚ) + ((k:ℚ) + 1) * 1111) * (12 / 2^145) := by
    have e : (256^32 : ℚ) = 2^256 := by norm_num
    rw [e, div_le_iff₀ (by positivity)]
    have e2 : ((Q:ℚ) + ((k:ℚ) + 1) * 1111) * (12 / 2^145) * 2^256 =
        12 * (((Q:ℚ) + ((k:ℚ) + 1) * 1111) * 2^111) := by ring
    rw [e2]
    nlinarith
  have h2 : (Q:ℚ) * capMax ≤ (Q:ℚ) * (9063 / (10000 * 2^105)) :=
    mul_le_mul_of_nonneg_left hc hq0
  have h3 : (k:ℚ) * verifierCharge40 ≤ (k:ℚ) * ((151/1000:ℚ) / 2^100) :=
    mul_le_mul_of_nonneg_left (by simpa only [div_div] using AspisNumeric.verifierCharge40_le) hk0
  have f1 : (0:ℚ) ≤ 3 / (100 * 2^100) - 12 / 2^145 - 9063 / (10000 * 2^105) := by norm_num
  have f2 : (0:ℚ) ≤ 1 / (1000 * 2^100) - 13332 / 2^145 - 1 / 2^126 := by norm_num
  have f3 : (0:ℚ) ≤ 1 / (10 * 2^100) - 13332 / 2^145 := by norm_num
  have g1 := mul_nonneg hq0 f1
  have g2 := mul_nonneg hk0 f2
  have e3 : (((3 / 100 : ℚ) * Q + (152 / 1000 : ℚ) * k + 1 / 10) / 2^100) =
      (Q:ℚ) * (3 / (100 * 2^100)) + (k:ℚ) * ((151/1000:ℚ) / 2^100) + (k:ℚ) * (1 / (1000 * 2^100)) +
        1 / (10 * 2^100) := by ring
  rw [e3]
  have denom : (256^32:ℚ) = (2:ℚ)^256 := by norm_num
  rw [denom] at hkap ⊢
  nlinarith

theorem campaign_bound_nodeC (single : SinglePassNodeC)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat)
    (hQ : Q ≤ 2^100) (hk : k ≤ 2^100)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤
      ((3/100:ℚ)*Q + (152/1000:ℚ)*k + 1/10)/(2:ℚ)^100 :=
  (campaign_count_nodeC single D A k Q hadv).trans (campaignRhsNodeC_le Q k hQ hk)

theorem nodeCampaignWin_le_one (D : LiteralByteProtocol.Decoder) (A : Adv) (k : Nat) :
    nodeCampaignWin D A k ≤ 1 := by
  unfold nodeCampaignWin
  exact (lazyMean_mono _ _ (fun v => nodeCampMass_le_one D v.2)).trans_eq
    (lazyMean_const _ _ _)

/-- D4 in the unchanged count t = Q+k, conditional on lane (c). -/
theorem campaign_D4_nodeC (single : SinglePassNodeC)
    (D : LiteralByteProtocol.Decoder) (A : Adv) (k Q : Nat) (hk1 : 1 ≤ k)
    (hadv : ∀ H : Bytes → State, advReads D (decision separatedNode) A H k [] [] ≤ Q) :
    nodeCampaignWin D A k ≤ ((Q:ℚ)+(k:ℚ))/(2:ℚ)^100 := by
  by_cases big : 2^100 ≤ Q+k
  · exact (nodeCampaignWin_le_one D A k).trans (work_ge_one Q k big)
  · have hQ : Q ≤ 2^100 := by omega
    have hk : k ≤ 2^100 := by omega
    have bound := campaign_bound_nodeC single D A k Q hQ hk hadv
    have kpos : (1:ℚ) ≤ k := by exact_mod_cast hk1
    have qpos : (0:ℚ) ≤ Q := Nat.cast_nonneg _
    refine bound.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith

#print axioms campaignRhsNodeC_le
#print axioms campaign_bound_nodeC
#print axioms nodeCampaignWin_le_one
#print axioms campaign_D4_nodeC
end AspisRR.RoundKSC2
end
