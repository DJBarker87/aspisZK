import GuardModelInterpolationSource
import GuardModelPrefixInsert
import GuardModelReductionCore

/-! Actual challenge-indexed family source directions and their prefix entries.
Public Geometry/NodeEmbedding are explicit identifications. No source equation,
coverage, or rank premise is added. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.GuardSufficiencyPrefix
open PTOP.GuardSufficiencyBalancedSource PTOP.GuardSufficiencyCoefficientSource
open PTOP.GuardSufficiencyColumnSparse
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

def familySource0 {Ch : Type} (c : Public Ch) (ch : Fin 3) (d : Fin 256) : Source WideE :=
  familyDirection0 c.alpha0 c.alpha1 ch (innerUnpack (n:=64) (Pi.single d 1))

def familySource1 {Ch : Type} (c : Public Ch) (ch : Fin 3) (d : Fin 64) : Source WideE :=
  familyDirection1 c.alpha0 c.alpha1 ch (Pi.single d 1)

theorem fixed_basis0_entries {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (d : Fin 256) :
    Eval0 (physicalRow 0) c (innerUnpack (n:=64) (Pi.single d 1)) =
      fun q => algebraMap M31 WideE (interpolation c 0 d.val q) := by
  funext q
  rw [fixed_eval0_apply,inner_unpack,line_single,one_mul]
  exact (fixed_interp0_nodes c lineNode AddedNodeEmbedding AddedGeometry d.val q).symm

theorem fixed_basis1_entries {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (d : Fin 64) :
    Eval1 c (Pi.single d 1) =
      fun q => algebraMap M31 WideE (interpolation c 1 d.val q) := by
  funext q
  change lineEval (Pi.single d 1) _ = _
  rw [line_single,one_mul]
  exact (fixed_interp1_nodes c lineNode AddedNodeEmbedding AddedGeometry d.val q).symm

theorem fixed_family0_prefix_entries {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (ch : Fin 3) (d : Fin 256) :
    modelPrefix c (familySource0 c ch d) =
      prefixInsert0 ch (fun q => algebraMap M31 WideE (interpolation c 0 d.val q)) := by
  unfold modelPrefix familySource0
  rw [family0_prefix,fixed_basis0_entries c lineNode AddedNodeEmbedding AddedGeometry d]
  rfl

theorem fixed_family1_prefix_entries {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (ch : Fin 3) (d : Fin 64) :
    modelPrefix c (familySource1 c ch d) =
      prefixInsert1 ch (fun q => algebraMap M31 WideE (interpolation c 1 d.val q)) := by
  unfold modelPrefix familySource1
  rw [family1_prefix,fixed_basis1_entries c lineNode AddedNodeEmbedding AddedGeometry d]
  rfl

#print axioms fixed_family0_prefix_entries
#print axioms fixed_family1_prefix_entries
end PTOP.GuardModel
