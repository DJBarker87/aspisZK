import AspisRR320Bound

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round320
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.RoundKSC2 AspisRR.RoundKS14
attribute [local instance] Classical.propDecidable

/-- A numerical comparison on work counts; no query-content condition is used. -/
theorem campaignBound_le_work (Q_H k n : Nat)
    (hpos : 1 ≤ Q_H+k+n) (hmax : Q_H+k+n ≤ 2^100) :
    campaignBound Q_H k n ≤ ((Q_H+k+n:Nat):ℚ)/(2:ℚ)^100 := by
  let W : ℚ := ((Q_H+k+n:Nat):ℚ)
  let B : ℚ := ((totalReadBound Q_H k n + (k+1)*1111:Nat):ℚ)
  have hw0 : 0 ≤ W := Nat.cast_nonneg _
  have hb0 : 0 ≤ B := Nat.cast_nonneg _
  have hw : W ≤ (2:ℚ)^100 := by
    dsimp only [W]
    exact_mod_cast hmax
  have hbn : totalReadBound Q_H k n + (k+1)*1111 ≤ 800000*(Q_H+k+n) := by
    unfold totalReadBound
    omega
  have hb : B ≤ 800000*W := by
    dsimp only [B, W]
    exact_mod_cast hbn
  have hbsq : B^2 ≤ (800000*W)^2 := by
    simpa only [pow_two] using mul_self_le_mul_self hb0 hb
  have hwsq : W^2 ≤ (2:ℚ)^100 * W := by nlinarith
  have hcol : 12*B^2/(2:ℚ)^256 ≤ (1/1000:ℚ)*W/(2:ℚ)^100 := by
    norm_num at hbsq hwsq ⊢
    nlinarith
  have hq0 : (0:ℚ) ≤ Q_H := Nat.cast_nonneg _
  have hk0 : (0:ℚ) ≤ k := Nat.cast_nonneg _
  have hn0 : (0:ℚ) ≤ n := Nat.cast_nonneg _
  have haff : cQ*Q_H + ck*k + ch*n + c0 ≤ (1/5:ℚ)*W := by
    dsimp only [W]
    push_cast
    norm_num [cQ, ck, ch, c0]
    linarith
  have haff' := div_le_div_of_nonneg_right haff (by positivity : (0:ℚ) ≤ 2^100)
  change (cQ*Q_H + ck*k + ch*n + c0)/(2:ℚ)^100 + 12*B^2/(2:ℚ)^256 ≤ W/(2:ℚ)^100
  norm_num at haff' hcol ⊢
  linarith

theorem campaign_work_bound {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t)
    (hpos : 1 ≤ Q_H+k+n) (hmax : Q_H+k+n ≤ 2^100) :
    nodeCampaignWin D (prodNK item29Node (Round196.extTape t) C D
      (decision separatedNode) fallback) k ≤ ((Q_H+k+n:Nat):ℚ)/(2:ℚ)^100 :=
  (campaign_bound_NK C D fallback Q_H budget t ht).trans (campaignBound_le_work Q_H k n hpos hmax)

/-- The probability cap covers large counts; an empty campaign contributes zero. -/
theorem campaign_work_bound_all {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t) :
    nodeCampaignWin D (prodNK item29Node (Round196.extTape t) C D
      (decision separatedNode) fallback) k ≤ ((Q_H+k+n:Nat):ℚ)/(2:ℚ)^100 := by
  by_cases big : 2^100 ≤ Q_H+k+n
  · have hw : (1:ℚ) ≤ ((Q_H+k+n:Nat):ℚ)/(2:ℚ)^100 := by
      apply (le_div_iff₀ (by positivity)).mpr
      norm_num only [one_mul]
      exact_mod_cast big
    exact (nodeCampaignWin_le_one D _ k).trans hw
  · by_cases pos : 1 ≤ Q_H+k+n
    · exact campaign_work_bound C D fallback Q_H budget t ht pos (by omega)
    · have hk : k = 0 := by omega
      have hwork : Q_H+k+n = 0 := by omega
      subst k
      have hm : nodeCampMass D [] = 0 := by
        simp [nodeCampMass, AspisV8R19.CausalFirstHitUnionBound.indicator,
          AspisV8R19.OracleResampling.mean_const]
      change nodeCampMass D [] ≤ ((Q_H+0+n:Nat):ℚ)/(2:ℚ)^100
      rw [hm]
      positivity

theorem table_zero_honest : campaignBound 0 1 0 =
    (152/1000:ℚ)/(2:ℚ)^100 + 12*4444^2/(2:ℚ)^256 := by
  norm_num [campaignBound, cQ, ck, ch, c0, collisionCharge, totalReadBound]

theorem table_one_honest : campaignBound 0 1 1 =
    (31565/100000:ℚ)/(2:ℚ)^100 + 12*790951^2/(2:ℚ)^256 := by
  norm_num [campaignBound, cQ, ck, ch, c0, collisionCharge, totalReadBound]

theorem table_large : campaignBound (2^40) (2^20) (2^20) =
    (19462851166208/625:ℚ)/(2:ℚ)^100 + 12*1926553929902^2/(2:ℚ)^256 := by
  norm_num [campaignBound, cQ, ck, ch, c0, collisionCharge, totalReadBound]

#print axioms campaignBound_le_work
#print axioms campaign_work_bound
#print axioms campaign_work_bound_all
#print axioms table_zero_honest
#print axioms table_one_honest
#print axioms table_large
end AspisRR.Round320
end
