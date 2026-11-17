import AspisRR34FreshMass
import AspisRR33FallbackRegion

/-! Fallback (c) AFTER the round-34 verifier join: no 975*capMax.
These are exact regions for named rational bounds, not RR_honest endpoints.
In particular c_P*Q_P is retained until the origin mass join is complete. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round35
open FS AspisR1 AspisRR.Round32 OraclePortStoredExperimentC4
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

/-- Pre-verifier issued calls. c_P must bound the actual selected entry;
an honest-prover cap is not silently used for the ideal simulator. -/
def priorWork (Q_H Q_P c_P c_sample : Nat) : Nat :=
  Q_H + c_P*Q_P + c_sample*Q_P

def freshFallback (Q_H Q_P c_P c_sample : Nat) : ℚ :=
  BinCombinedMerkleCollision.kappa (priorWork Q_H Q_P c_P c_sample + 1111) +
    ((priorWork Q_H Q_P c_P c_sample : Nat) : ℚ) * AspisPerStep.RowStarts.capMax +
      AspisRowStarts40.verifierCharge40 + 1/(2:ℚ)^126

/-- Round34's proved complete-log bound, in the retained fallback notation.
The entry and sampler costs remain separate source conformance conditions. -/
theorem costed_fresh_fallback {Seed : Type}
    (sample : Nat → Seed → Program Bytes State (Public × Witness))
    (entry : Public → Witness → Seed → Program Bytes State AspisRR.Reply)
    (c_P c_sample Q_H Q_P : Nat) (entryCap : AspisRR.Round33.EntryQueryCap entry c_P)
    (sampleCap : AspisRR.VisitTrace.SamplerQueryCap sample c_sample)
    (nc pc : Nat → Seed) (adv : AspisRR.Adversary)
    (budget : ∀ H, let r := eval H (AspisRR.game sample entry nc pc adv 0 [] [] 0)
      r.2.hashCalls ≤ Q_H ∧ r.2.proverCalls ≤ Q_P)
    (D : LiteralByteProtocol.Decoder) (produced : AspisRR.Run → List State) :
    lazyMean
      (AspisRR.experiment D AspisR33.dV_aspisR33 (AspisRR.game sample entry nc pc adv 0 [] [] 0))
      emptyTable
      (AspisRR.HonestIdeal.coinScore (AspisRR.RootSplit.FreshKS produced)) ≤
        freshFallback Q_H Q_P c_P c_sample := by
  simpa only [freshFallback, priorWork, add_assoc] using
    Round34.costed_freshKS_total_bound sample entry c_P c_sample Q_H Q_P entryCap sampleCap
      nc pc adv budget D produced

def freshMargin (Q_H Q_P c_P c_sample : Nat) : ℚ :=
  ((Q_H:ℚ)+1)/(2:ℚ)^100 -
    ((priorWork Q_H Q_P c_P c_sample : Nat) : ℚ)*AspisPerStep.RowStarts.capMax -
      AspisRowStarts40.verifierCharge40 - 1/(2:ℚ)^126

theorem fresh_region_iff (Q_H Q_P c_P c_sample : Nat) :
    freshFallback Q_H Q_P c_P c_sample ≤ ((Q_H:ℚ)+1)/(2:ℚ)^100 ↔
      6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat) : ℚ))^2 ≤
        (2:ℚ)^256 * freshMargin Q_H Q_P c_P c_sample := by
  have collision : BinCombinedMerkleCollision.kappa (priorWork Q_H Q_P c_P c_sample + 1111) =
      6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat) : ℚ))^2 / (2:ℚ)^256 := by
    unfold BinCombinedMerkleCollision.kappa
    norm_num
  have scaled : BinCombinedMerkleCollision.kappa (priorWork Q_H Q_P c_P c_sample + 1111) ≤
      freshMargin Q_H Q_P c_P c_sample ↔
      6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat) : ℚ))^2 ≤
        (2:ℚ)^256 * freshMargin Q_H Q_P c_P c_sample := by
    rw [collision, div_le_iff₀ (show (0:ℚ) < 2^256 by positivity)]
    simp only [mul_comm]
  rw [← scaled]
  unfold freshFallback freshMargin
  constructor <;> intro h <;> linarith only [h]

/-- With SamplerOracleFree, c_sample=0. This is the exact (Q_H,Q_P,c_P)
region, including Q_H=0, not a rough Q_H >= c_P*Q_P heuristic. -/
theorem oracle_free_region (Q_H Q_P c_P : Nat) :
    freshFallback Q_H Q_P c_P 0 ≤ ((Q_H:ℚ)+1)/(2:ℚ)^100 ↔
      6 * (((Q_H + c_P*Q_P + 1111 : Nat) : ℚ))^2 ≤
        (2:ℚ)^256 *
          (((Q_H:ℚ)+1)/(2:ℚ)^100 -
            ((Q_H+c_P*Q_P : Nat):ℚ)*AspisPerStep.RowStarts.capMax -
              AspisRowStarts40.verifierCharge40 - 1/(2:ℚ)^126) := by
  simpa only [freshMargin, priorWork, Nat.zero_mul, Nat.add_zero] using
    fresh_region_iff Q_H Q_P c_P 0

/-- The envelope keeps the public-density hybrid loss OUTSIDE the pole
factor, as in RR_honest_round7_split. Reuse/WH/hybrid are unestimated masses
or losses, not hypotheses asserting that any is small. -/
def honestFallback (Q_H Q_P c_P c_sample poleCap : Nat) (reuse wh hybrid : ℚ) : ℚ :=
  campaignPoleFactor poleCap Q_P * (freshFallback Q_H Q_P c_P c_sample + reuse + wh) + hybrid

def honestMargin (Q_H Q_P c_P c_sample poleCap : Nat) (reuse wh hybrid : ℚ) : ℚ :=
  (((Q_H:ℚ)+1)/(2:ℚ)^100 - hybrid) / campaignPoleFactor poleCap Q_P -
    ((priorWork Q_H Q_P c_P c_sample : Nat):ℚ)*AspisPerStep.RowStarts.capMax -
      AspisRowStarts40.verifierCharge40 - 1/(2:ℚ)^126 - reuse - wh

/-- Full all-term test for the expression; no source or endpoint claim. -/
theorem honest_region_iff (Q_H Q_P c_P c_sample poleCap : Nat) (reuse wh hybrid : ℚ)
    (range : poleCap * AspisRR.Fixed.reductionMultiplicity < AspisRR.Fixed.rawChallengeCount) :
    honestFallback Q_H Q_P c_P c_sample poleCap reuse wh hybrid ≤ ((Q_H:ℚ)+1)/(2:ℚ)^100 ↔
      6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat):ℚ))^2 ≤
        (2:ℚ)^256 * honestMargin Q_H Q_P c_P c_sample poleCap reuse wh hybrid := by
  have positive := campaignPoleFactor_positive poleCap Q_P range
  have collision : BinCombinedMerkleCollision.kappa (priorWork Q_H Q_P c_P c_sample + 1111) =
      6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat):ℚ))^2 / (2:ℚ)^256 := by
    unfold BinCombinedMerkleCollision.kappa
    norm_num
  have scaled : BinCombinedMerkleCollision.kappa (priorWork Q_H Q_P c_P c_sample + 1111) ≤
      honestMargin Q_H Q_P c_P c_sample poleCap reuse wh hybrid ↔
      6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat):ℚ))^2 ≤
        (2:ℚ)^256 * honestMargin Q_H Q_P c_P c_sample poleCap reuse wh hybrid := by
    rw [collision, div_le_iff₀ (show (0:ℚ) < 2^256 by positivity)]
    simp only [mul_comm]
  rw [← scaled]
  unfold honestFallback honestMargin freshFallback
  rw [le_sub_iff_add_le, le_sub_iff_add_le, le_sub_iff_add_le,
    le_sub_iff_add_le, le_sub_iff_add_le, le_div_iff₀ positive]
  constructor <;> intro h <;> nlinarith only [h]

theorem honest_normalised_iff (Q_H Q_P c_P c_sample poleCap : Nat) (reuse wh hybrid : ℚ) :
    honestFallback Q_H Q_P c_P c_sample poleCap reuse wh hybrid / ((Q_H:ℚ)+1) ≤ 1/(2:ℚ)^100 ↔
      honestFallback Q_H Q_P c_P c_sample poleCap reuse wh hybrid ≤ ((Q_H:ℚ)+1)/(2:ℚ)^100 := by
  rw [div_le_iff₀ (show (0:ℚ) < (Q_H:ℚ)+1 by positivity)]
  constructor <;> intro h <;> nlinarith only [h]

/-- poleCap=1088 is tied to client pin ea976ef67b6; this instantiates only
arithmetic, not PoleAfterCommit or the raw-chi association. -/
theorem honest_region_1088 (Q_H Q_P c_P c_sample : Nat) (reuse wh hybrid : ℚ) :
    honestFallback Q_H Q_P c_P c_sample 1088 reuse wh hybrid ≤ ((Q_H:ℚ)+1)/(2:ℚ)^100 ↔
      6 * (((priorWork Q_H Q_P c_P c_sample + 1111 : Nat):ℚ))^2 ≤
        (2:ℚ)^256 * honestMargin Q_H Q_P c_P c_sample 1088 reuse wh hybrid :=
  honest_region_iff Q_H Q_P c_P c_sample 1088 reuse wh hybrid
    ((deltaBar_lt_one_iff 1088).mp deltaBar_1088_range.2)

#print axioms costed_fresh_fallback
#check @costed_fresh_fallback
#print axioms fresh_region_iff
#print axioms oracle_free_region
#print axioms honest_region_iff
#print axioms honest_normalised_iff
#print axioms honest_region_1088
#check @oracle_free_region
#check @honest_region_iff
#check @honest_normalised_iff
#check @honest_region_1088
end AspisRR.Round35
end
