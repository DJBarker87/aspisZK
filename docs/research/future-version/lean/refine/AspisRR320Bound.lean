import AspisRR320Campaign
import AspisRR320Reads
import AspisRR319Bound

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round320
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round318 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.RoundKSC3 AspisRR.RoundKSW4
open AspisRR.Round317 (campOriginsAt campOriginsAt_separated)
open AspisRR.RoundKS14
open AspisPerStep.RowStarts AspisRowStarts40
attribute [local instance] Classical.propDecidable

def cQ : ℚ := 9063/320000
def ck : ℚ := 152/1000
def ch : ℚ := 16365/100000
def c0 : ℚ := 0

/-- Both collision terms, with the total-read budget made explicit. -/
def collisionCharge (Q_H k n : Nat) : ℚ :=
  12 * ((totalReadBound Q_H k n + (k+1)*1111 : Nat):ℚ)^2 / (2:ℚ)^256

def campaignBound (Q_H k n : Nat) : ℚ :=
  (cQ*Q_H + ck*k + ch*n + c0)/(2:ℚ)^100 + collisionCharge Q_H k n

theorem collisionCharge_eq (Q_H k n : Nat) :
    collisionCharge Q_H k n = Round319.collisionCharge (totalReadBound Q_H k n) k := by
  unfold collisionCharge Round319.collisionCharge BinCombinedMerkleCollision.kappa
  norm_num only [show (256:ℚ)^32 = (2:ℚ)^256 by norm_num]
  ring

theorem campaign_split_NK {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t) :
    nodeCampaignWin D (prodNK item29Node (Round196.extTape t) C D
      (decision separatedNode) fallback) k ≤
      (Q_H:ℚ)*capMax + (k:ℚ)*verifierCharge40 +
      routeMassDec NodeDec D (originProdNK item29Node (Round196.extTape t) C D
        (decision separatedNode) fallback) k + collisionCharge Q_H k n + (k:ℚ)/(2:ℚ)^126 := by
  have hb : ∀ H : Bytes → State,
      RoundKS4.advReads D (decision separatedNode)
        (eraseAdv (originProdNK item29Node (Round196.extTape t) C D
          (decision separatedNode) fallback)) H k [] [] ≤ totalReadBound Q_H k n := by
    simpa only [erase_originProdNK] using total_reads_le C D fallback Q_H budget t ht
  have hz : ∀ H : Bytes → State,
      segmentAsks (eval H (campOrigins D
        (originProdNK item29Node (Round196.extTape t) C D (decision separatedNode) fallback)
        k [] [])).2.2 ≤ Q_H := by
    intro H
    rw [← campOriginsAt_separated]
    exact segmentAsks_matched_budgetAt item29Node C D _ fallback Q_H budget t ht H
  have result := RoundKSC5.campaign_split_final D
    (originProdNK item29Node (Round196.extTape t) C D (decision separatedNode) fallback)
    k (totalReadBound Q_H k n) Q_H hb hz
  simpa only [erase_originProdNK, collisionCharge_eq, Round319.collisionCharge] using result

/-- A bound for the concrete ported campaign; freshness and terminal transport are separate. -/
theorem campaign_bound_NK {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder)
    (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t) :
    nodeCampaignWin D (prodNK item29Node (Round196.extTape t) C D
      (decision separatedNode) fallback) k ≤ campaignBound Q_H k n := by
  have hb := campaign_split_NK C D fallback Q_H budget t ht
  have hr := routeMass_sharp (Round196.extTape t) C D fallback
  have hq := mul_le_mul_of_nonneg_left Round319.cap_units (Nat.cast_nonneg Q_H : (0:ℚ) ≤ Q_H)
  have hk := mul_le_mul_of_nonneg_left Round319.submission_units (Nat.cast_nonneg k : (0:ℚ) ≤ k)
  unfold campaignBound cQ ck ch c0 honestCallCharge Round319.cQ Round319.ck at *
  linarith

#print axioms collisionCharge_eq
#print axioms campaign_split_NK
#print axioms campaign_bound_NK
end AspisRR.Round320
end
