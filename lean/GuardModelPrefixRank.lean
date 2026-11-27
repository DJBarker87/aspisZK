import GuardModelWideRankCore
import GuardModelRankPredicate
import GuardModelInterpolationSource

/-! The two actual interpolation charts discharge evaluation surjectivity.
The public-domain identifications are named; no rank premise is added. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencyBalancedSource
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000
attribute [local irreducible] modelPrefix

/-- The return proposition is inferred from the already checked generic rank
 theorem, to avoid elaborating concrete range modules before its map is fixed. -/
def fixed_prefix_rank196 {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (passed : guard4Fixed c) :=
  PTOP.GuardSufficiencyChartLift.prefix_rank196_from_charts (f:=M31) (E:=WideE)
    (algebraMap M31 WideE)
    (fun ch => c.alpha0^(ch.val+1)) (fun ch => c.alpha1^(ch.val+1))
    (Eval0 (physicalRow 0) c) (Eval1 c) interpolationDirection0 interpolationDirection1
    (fun d : Fin 22 => interpolation c 0 d.val) (fun d : Fin 22 => interpolation c 1 d.val)
    (fixed_eval0_entries c lineNode AddedNodeEmbedding AddedGeometry)
    (fixed_eval1_entries c lineNode AddedNodeEmbedding AddedGeometry)
    (fixed_both_interpolation_charts c passed).1 (fixed_both_interpolation_charts c passed).2

#print axioms fixed_prefix_rank196
end PTOP.GuardModel
