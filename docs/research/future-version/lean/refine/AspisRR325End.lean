import AspisRR325Campaign
import AspisRR325Semantics

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round325
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round320 AspisRR.Round324
attribute [local instance] Classical.propDecidable

/-- Keep the count: only its positive-event indicator is bounded by that count. -/
theorem positive_indicator_le_count (m : Nat) :
    (if 0 < m then (1:ℚ) else 0) ≤ (m:ℚ) := by
  split
  next hp => exact_mod_cast (show 1 ≤ m by omega)
  next => positivity

/-- Freshness summation is retained exactly; the resulting event reaches the node campaign. -/
theorem item29_fresh_indicator (tape : Nat → State) {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State)
    (coins : HonestIdeal.Coins) :
    (if 0 < blockFreshScore (Round321.drawn item29Node) (nodeFailsAt item29Node D)
        (Round272.cut (blocks item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) H)) coins
      then (1:ℚ) else 0) ≤
      if ∃ r ∈ (eval H (RoundKS2.camp D (RoundKS14.decision RoundKS14.separatedNode)
        (prodNK item29Node tape C D (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2,
        RoundKSC2.nodeFails D r coins then 1 else 0 := by
  have hi := item29_freshScore_event tape C D fallback H coins
  split <;> split <;> simp_all

/-- Budget-only bound for the indexed node terminal-failure observable under genNK.
This statement does not assert any of the standalone semantic residual targets. -/
theorem RR_end_NK {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H) :
    mean (fun t : Fin n → State => terminalKMass item29Node (Round196.extTape t) C D
      (RoundKS14.decision RoundKS14.separatedNode)) ≤
      ((9063/320000:ℚ)*Q_H + (152/1000:ℚ)*k + (16365/100000:ℚ)*n)/(2:ℚ)^100 +
      6 * ((totalReadBound Q_H k n + (k+1)*1111 : Nat):ℚ)^2/(2:ℚ)^256 +
      BinCombinedMerkleCollision.kappa (totalReadBound Q_H k n + (k+1)*1111) +
      (n.choose 2 : ℚ)/(2:ℚ)^256 := by
  have hb := terminal_seed_averaged C D fallback Q_H budget
  rw [campaignBound,collisionCharge_eq] at hb
  simpa only [cQ,ck,ch,c0,add_zero,Round319.collisionCharge,Round321.seedCollision,
    add_assoc] using hb

/-- Owner decision 34 retains the work count Q_H+k+n and the explicit seed correction. -/
theorem RR_end_NK_work {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q_H : Nat)
    (budget : AdvBudgetNK item29Node C D (RoundKS14.decision RoundKS14.separatedNode) Q_H) :
    mean (fun t : Fin n → State => terminalKMass item29Node (Round196.extTape t) C D
      (RoundKS14.decision RoundKS14.separatedNode)) ≤
      ((Q_H+k+n:Nat):ℚ)/(2:ℚ)^100 + (n.choose 2:ℚ)/(2:ℚ)^256 := by
  have hm := mean_mono (fun t : Fin n → State =>
    item29_terminal_campaign_mass (Round196.extTape t) C D fallback)
  exact hm.trans (Round321.campaign_work_seed_averaged C D fallback Q_H budget)

/-- The displayed numerical expression, with no hidden seed or collision term. -/
def terminalBound (Q_H k n : Nat) : ℚ := campaignBound Q_H k n + Round321.seedCollision n

theorem table_zero_honest : terminalBound 0 1 0 =
    (152/1000:ℚ)/(2:ℚ)^100 + 12*4444^2/(2:ℚ)^256 := by
  rw [terminalBound,Round320.table_zero_honest]
  norm_num [Round321.seedCollision]

theorem table_one_honest : terminalBound 0 1 1 =
    (31565/100000:ℚ)/(2:ℚ)^100 + 12*790951^2/(2:ℚ)^256 := by
  rw [terminalBound,Round320.table_one_honest]
  norm_num [Round321.seedCollision]

theorem table_large : terminalBound (2^40) (2^20) (2^20) =
    (19462851166208/625:ℚ)/(2:ℚ)^100 +
      12*1926553929902^2/(2:ℚ)^256 + 549755289600/(2:ℚ)^256 := by
  rw [terminalBound,Round320.table_large]
  norm_num [Round321.seedCollision,Nat.choose_two_right]

#print axioms positive_indicator_le_count
#print axioms item29_fresh_indicator
#print axioms RR_end_NK
#print axioms RR_end_NK_work
#print axioms table_zero_honest
#print axioms table_one_honest
#print axioms table_large
end AspisRR.Round325
end
