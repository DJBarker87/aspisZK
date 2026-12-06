import AspisRR320Num
import AspisRR196_Seeds

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round321
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.OracleResampling
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.RoundKSC2 AspisRR.RoundKS14 AspisRR.Round320
attribute [local instance] Classical.propDecidable

/-- The sampler has one independent uniform State seed per honest call. -/
def seedCollision (n : Nat) : ℚ := (n.choose 2 : ℚ) / (2:ℚ)^256

/-- This lane samples State, including zero, rather than the salt lane's NZ carrier. -/
theorem seed_collision_bound (n : Nat) :
    mean (fun t : Fin n → State => if Function.Injective t then (0:ℚ) else 1) ≤
      seedCollision n := Round196.seeds_not_injective n

/-- Average a pointwise distinct-seed bound, paying for all colliding tapes. -/
theorem average_of_injective {n : Nat} (f : (Fin n → State) → ℚ) (b : ℚ)
    (hb : 0 ≤ b) (cap : ∀ t, f t ≤ 1)
    (good : ∀ t, Function.Injective t → f t ≤ b) :
    mean f ≤ b + seedCollision n := by
  have pt : ∀ t, f t ≤ b + (if Function.Injective t then (0:ℚ) else 1) := by
    intro t
    by_cases ht : Function.Injective t
    · simpa only [if_pos ht, add_zero] using good t ht
    · rw [if_neg ht]
      exact (cap t).trans (by linarith)
  calc mean f ≤ mean (fun t => b + (if Function.Injective t then (0:ℚ) else 1)) :=
        FS.mean_mono pt
    _ = b + mean (fun t : Fin n → State => if Function.Injective t then (0:ℚ) else 1) := by
        unfold mean
        rw [Finset.sum_add_distrib, add_div, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        have hc : (Fintype.card (Fin n → State) : ℚ) ≠ 0 := by
          exact_mod_cast Fintype.card_ne_zero
        rw [mul_div_cancel_left₀ b hc]
    _ ≤ b + seedCollision n := by
        have h := seed_collision_bound n
        linarith

/-- C is fixed before the uniform tape is drawn; oracle randomness is inside nodeCampaignWin. -/
def averagedCampaignWin {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (fallback : Input) : ℚ :=
  mean (fun t : Fin n → State => nodeCampaignWin D
    (prodNK item29Node (Round196.extTape t) C D (decision separatedNode) fallback) k)

/-- No injectivity premise remains. The budget is the existing structural ask-read budget. -/
theorem campaign_bound_seed_averaged {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H) :
    averagedCampaignWin C D fallback ≤ campaignBound Q_H k n + seedCollision n := by
  apply average_of_injective
  · unfold campaignBound collisionCharge cQ ck ch c0
    positivity
  · intro t
    exact nodeCampaignWin_le_one D _ k
  · intro t ht
    exact campaign_bound_NK C D fallback Q_H budget t ht

/-- The old work bound averaged over the model sampler, with the correction explicit. -/
theorem campaign_work_seed_averaged {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H) :
    averagedCampaignWin C D fallback ≤ ((Q_H+k+n:Nat):ℚ)/(2:ℚ)^100 + seedCollision n := by
  apply average_of_injective
  · positivity
  · intro t
    exact nodeCampaignWin_le_one D _ k
  · intro t ht
    exact campaign_work_bound_all C D fallback Q_H budget t ht

theorem seed_units_one : seedCollision 1 * (2:ℚ)^100 = 0 := by
  norm_num [seedCollision]

theorem seed_units_large : seedCollision (2^20) * (2:ℚ)^100 =
    (549755289600:ℚ)/(2:ℚ)^156 := by
  norm_num [seedCollision, Nat.choose_two_right]

#print axioms seed_collision_bound
#print axioms average_of_injective
#print axioms campaign_bound_seed_averaged
#print axioms campaign_work_seed_averaged
#print axioms seed_units_one
#print axioms seed_units_large
end AspisRR.Round321
end
