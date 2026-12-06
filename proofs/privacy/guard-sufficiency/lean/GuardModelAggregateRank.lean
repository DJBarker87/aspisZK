import GuardModelPrefixTransport

/-! Aggregate rank from the actual corrected guard and constructed source
vectors. No rank, source-section, kernel-membership or round-equation premise
is retained. Public-domain identifications remain explicitly named. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencyBalancedSource
open PTOP.GuardSufficiencyS2
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

def fixed_aggregate_rank213 {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (passed : guard4Fixed c) :=
  guard4_source_aggregate213 (f:=M31) (K:=QM31) (E:=WideE)
    (matricesFixed c) (algebraMap M31 WideE) c.alpha0 c.alpha1
    (Eval0 (physicalRow 0) c) (Eval1 c) interpolationDirection0 interpolationDirection1
    (Tail (physicalRow 0) c) (guardTailDirection0 c) (guardTailDirection1 c)
    (roundInitial c.kappa) (roundFinal (PTOP.SpecAttemptPivot.weights (physicalRow 0) c) c.alpha0 c.alpha1)
    (fixed_guard_tail0_suffix c)
    (fixed_guard_eval0 c lineNode AddedNodeEmbedding AddedGeometry)
    (fixed_guard_eval1 c lineNode AddedNodeEmbedding AddedGeometry)
    (fixed_guard_tail0_sourcePrefix c lineNode AddedNodeEmbedding AddedGeometry passed)
    (fixed_guard_tail1_sourcePrefix c lineNode AddedNodeEmbedding AddedGeometry passed)
    (fixed_guard_tail0_entry c AddedGeometry.1 AddedEmbedding)
    (fixed_guard_tail1_entry c AddedGeometry.1 AddedEmbedding)
    (fixed_round_map c) passed.2.2.2.2.2

#print axioms fixed_aggregate_rank213
end PTOP.GuardModel
