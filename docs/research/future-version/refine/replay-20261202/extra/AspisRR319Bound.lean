import AspisRR319Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round319
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.AdaptiveFirstReadLaw
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round226 AspisRR.Round228 AspisRR.Round296 AspisRR.RoundKSC1
open AspisRR.RoundKSC2 AspisRR.RoundKSC3 AspisRR.Round318
open AspisRR.Round317 (campOriginsAt campOriginsAt_separated)
open AspisPerStep.WeightedFirstRead AspisPerStep.RowStarts AspisCharge40
open DecodedFirstReadUnionBound AspisRR.Round216
open AspisRR.Round312 AspisRR.Round314 AspisRR.Round315 AspisRR.Round316
open AspisRR.RoundKSW4
attribute [local instance] Classical.propDecidable

open AspisRowStarts40 AspisRR.RoundKS14

/-- Owner decision 34, 25 November 2026: observed honest spends are work units. -/
def attackerWork (Q_H k n : Nat) : Nat := Q_H + k + n

theorem attackerWork_zero (Q_H k : Nat) : attackerWork Q_H k 0 = Q_H + k := by
  simp only [attackerWork, Nat.add_zero]

/-- Coefficients in units of 2^-100; the honest-call coefficient exceeds one. -/
def cQ : ℚ := 9063/320000
def ck : ℚ := 152/1000
def chRaw : ℚ := 2375854377/320000

def collisionCharge (Q k : Nat) : ℚ :=
  6 * ((Q+(k+1)*1111:Nat):ℚ)^2/(2:ℚ)^256 +
    BinCombinedMerkleCollision.kappa (Q+(k+1)*1111)

theorem rawCallCharge_units : rawCallCharge ≤ chRaw / (2:ℚ)^100 := by
  have hp := AspisRR.Round217.perCall_le_tight
  have hc := AspisNumeric.capMax_le_tight
  unfold rawCallCharge chRaw
  norm_num at hp hc ⊢
  linarith

theorem raw_coefficient_above_one : (1:ℚ) < chRaw := by norm_num [chRaw]

theorem cap_units : capMax ≤ cQ / (2:ℚ)^100 := by
  have h := AspisNumeric.capMax_le_tight
  norm_num [cQ] at h ⊢
  exact h

theorem submission_units : verifierCharge40 + 1/(2:ℚ)^126 ≤ ck/(2:ℚ)^100 := by
  have h := AspisNumeric.verifierCharge40_le
  norm_num [ck] at h ⊢
  linarith

/-- A concrete campaign bound with the unconditional raw honest-call coefficient.
This is a model campaign theorem; it is not the terminal-arm consumer. -/
theorem campaign_bound_NK_raw {n k : Nat} (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (Q Q_H : Nat)
    (askBudget : AdvBudgetNKAt C D (decision separatedNode) Q_H)
    (t : Fin n → State) (ht : Function.Injective t)
    (readBudget : ∀ H : Bytes → State,
      RoundKS4.advReads D (decision separatedNode)
        (prodNKAt (Round196.extTape t) C D (decision separatedNode) fallback) H k [] [] ≤ Q) :
    nodeCampaignWin D
      (prodNKAt (Round196.extTape t) C D (decision separatedNode) fallback) k ≤
      (cQ * Q_H + ck * k + chRaw * n + 0)/(2:ℚ)^100 + collisionCharge Q k := by
  have hb := campaign_split_NK_separated C D fallback Q Q_H askBudget t ht readBudget
  have hr := routeMass_raw (Round196.extTape t) C D fallback
  have hr' := mul_le_mul_of_nonneg_left rawCallCharge_units (Nat.cast_nonneg n : (0:ℚ) ≤ n)
  have hq := mul_le_mul_of_nonneg_left cap_units (Nat.cast_nonneg Q_H : (0:ℚ) ≤ Q_H)
  have hk := mul_le_mul_of_nonneg_left submission_units (Nat.cast_nonneg k : (0:ℚ) ≤ k)
  unfold collisionCharge at *
  linarith

/-- This fallback expression already exceeds the work line at one observed call.
It is not a lower bound on the actual success probability. -/
theorem raw_affine_exceeds_work :
    ((cQ*0 + ck*1 + chRaw*1 + 0)/(2:ℚ)^100) >
      (attackerWork 0 1 1 : ℚ)/(2:ℚ)^100 := by
  norm_num [cQ, ck, chRaw, attackerWork]

#print axioms attackerWork_zero
#print axioms rawCallCharge_units
#print axioms raw_coefficient_above_one
#print axioms cap_units
#print axioms submission_units
#print axioms campaign_bound_NK_raw
#print axioms raw_affine_exceeds_work
end AspisRR.Round319
end
