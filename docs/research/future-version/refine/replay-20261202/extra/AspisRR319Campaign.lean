import AspisRR319Once
import AspisRR319Honest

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

/-- Structural accounting keeps the honest programs opaque during the induction. -/
theorem prefix_route_le {Seed : Type} (sample : Nat → Seed → Program Bytes State Public)
    (code : Seed → Public → History → Program Bytes State (JointCall SRun))
    (nc pc : Nat → Seed) (B : ℚ) (hB : 0 ≤ B) (H : Bytes → State)
    (hs : ∀ j T, routeWeightDec NodeDec T
      ((eval H (sample j (nc j))).1.map (fun q => (false,q))) = 0)
    (hc : ∀ j x h T, routeWeightDec NodeDec T
      ((eval H (code (pc j) x h)).1.map (fun q => (false,q))) ≤ B)
    {n k : Nat} (C : CampNK n k) (D : LiteralByteProtocol.Decoder) (d : Decision)
    (j : Nat) (h : History) (i : Nat) (T : Table Bytes State) :
    routeWeightDec NodeDec T (originEval H
      (originSegmentAt sample code nc pc D d C j h i)).1 ≤ (n:ℚ) * B := by
  induction C generalizing j h i T with
  | stop => simp [originSegmentAt, originEval, routeWeightDec]
  | ask a f ih =>
      simp only [originSegmentAt, originEval, routeWeightDec, Bool.true_eq_false,
        false_and, ite_false, zero_add]
      exact ih _ _ _ _ _
  | @call n k f ih =>
      simp only [originSegmentAt, originEval_bind, originEval_mark, track_eval,
        route_append, hs, zero_add, List.map_map,
        show (Prod.snd ∘ (fun q : Bytes × State => (false,q))) = id from rfl,
        List.map_id]
      calc
        _ ≤ B + (n:ℚ) * B := add_le_add (hc j _ _ _) (ih _ _ _ _ _)
        _ = _ := by push_cast; ring
  | submit P f ih =>
      cases i with
      | zero =>
          simp only [originSegmentAt, originEval_bind, originEval_mark, track_eval,
            originEval, List.append_nil, route_true_zero]
          exact mul_nonneg (Nat.cast_nonneg _) hB
      | succ i =>
          simp only [originSegmentAt, originEval_bind, originEval_mark, track_eval,
            route_append, route_true_zero, zero_add]
          exact ih _ _ _ _ _

/-- The local bounds are proved for the concrete programs, not assumed of the campaign. -/
theorem prefix_route_raw {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (d : Decision) (H : Bytes → State)
    (j : Nat) (h : History) (i : Nat) (T : Table Bytes State) :
    routeWeightDec NodeDec T (originEval H (originSegmentAt
      (Round196.sampleN tape) (Round196.callCodeN tape)
      Round155.tape Round155.tape D d C j h i)).1 ≤ (n:ℚ) * rawCallCharge := by
  apply prefix_route_le _ _ _ _ _ rawCallCharge_nonneg H
  · intro j T
    exact sampler_route_zero tape H j T
  · intro j x h T
    exact call_route_raw tape _ x h H T

/-- The actual campaign has at most one raw honest-call charge per CALL constructor. -/
theorem campaign_route_raw {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) (H : Bytes → State) :
    segmentRouteDec NodeDec emptyTable
      (eval H (campOrigins D (originProdNKAt tape C D
        (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] [])).2.2 ≤
      (n:ℚ) * rawCallCharge := by
  rw [← campOriginsAt_separated]
  cases k with
  | zero =>
      simp only [campOriginsAt, eval, segmentRouteDec]
      exact mul_nonneg (Nat.cast_nonneg _) rawCallCharge_nonneg
  | succ m =>
      rw [campaign_route_exact]
      exact prefix_route_raw tape C D _ H 0 Round168.Fixed.initial m emptyTable

/-- Expected route mass of the concrete origin-marked execution. -/
theorem routeMass_raw {n k : Nat} (tape : Nat → State) (C : CampNK n k)
    (D : LiteralByteProtocol.Decoder) (fallback : Input) :
    routeMassDec NodeDec D (originProdNKAt tape C D
      (RoundKS14.decision RoundKS14.separatedNode) fallback) k ≤ (n:ℚ) * rawCallCharge := by
  unfold routeMassDec
  calc
    _ ≤ lazyMean (campOrigins D (originProdNKAt tape C D
        (RoundKS14.decision RoundKS14.separatedNode) fallback) k [] []) emptyTable
        (fun _ => (n:ℚ) * rawCallCharge) :=
      AllAddressFiatShamir.lazyMean_mono_of_eval _ _ _
        (fun H => campaign_route_raw tape C D fallback H)
    _ = _ := FS.lazyMean_const _ _ _

#print axioms prefix_route_le
#print axioms prefix_route_raw
#print axioms campaign_route_raw
#print axioms routeMass_raw
end AspisRR.Round319
end
