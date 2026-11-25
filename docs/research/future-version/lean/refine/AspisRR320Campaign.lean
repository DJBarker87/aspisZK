import AspisRR320Accounting
import AspisRR320Route

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round320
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

/-- The local bounds are proved for the concrete programs, not assumed of the campaign. -/
theorem prefix_route_sharp {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (j : Nat) (h : History) (i : Nat) (T : Table Bytes State) :
    routeWeightDec NodeDec T (originEval H (originSegmentAt
      (Round196.sampleN tape) (callCodeN item29Node tape)
      Round155.tape Round155.tape D d C j h i)).1 ≤ (n:ℚ) * honestCallCharge := by
  apply Round319.prefix_route_le _ _ _ _ _ honestCallCharge_nonneg H
  · intro j T
    exact sampler_route_zero tape H j T
  · intro j x h T
    exact call_route_sharp tape _ x h H T

/-- The actual campaign has at most one chain charge per CALL constructor. -/
theorem campaign_route_sharp {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    segmentRouteDec NodeDec emptyTable
      (eval H (campOrigins D (originProdNK item29Node tape C D
        (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2.2 ≤
      (n:ℚ) * honestCallCharge := by
  rw [← campOriginsAt_separated]
  cases k with
  | zero =>
      simp only [campOriginsAt, eval, segmentRouteDec]
      exact mul_nonneg (Nat.cast_nonneg _) honestCallCharge_nonneg
  | succ m =>
      rw [campaign_route_exact]
      exact prefix_route_sharp tape C D _ H 0 Round168.Fixed.initial m emptyTable

/-- Expected route mass of the concrete origin-marked execution. -/
theorem routeMass_sharp {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    routeMassDec NodeDec D (originProdNK item29Node tape C D
      (RoundKS14.decision RoundKS14.separatedNode) fallback) k ≤ (n:ℚ) * honestCallCharge := by
  unfold routeMassDec
  calc
    _ ≤ lazyMean (campOrigins D (originProdNK item29Node tape C D
        (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] []) emptyTable
        (fun _ => (n:ℚ) * honestCallCharge) :=
      AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _
        (fun H => campaign_route_sharp tape C D fallback H)
    _ = _ := FS.lazyMean_const _ _ _

#print axioms prefix_route_sharp
#print axioms campaign_route_sharp
#print axioms routeMass_sharp
end AspisRR.Round320
end
