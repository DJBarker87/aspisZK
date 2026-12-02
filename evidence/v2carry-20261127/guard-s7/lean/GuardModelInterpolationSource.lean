import GuardModelInterpolationCore
import GuardModelLineBasisCore
import GuardModelTailSuffix
import GuardSufficiencyChartLift
import GuardSufficiencyBalancedSource

/-! Interpolation chart/source join. ADDED NodeEmbedding is an explicit
public-domain model identification, not a new challenge non-degeneracy test.
It must be discharged by the source-fixed domain before the instance theorem. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.ProtocolRecords PTOP.FoldCoset
open PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencyCoefficientSource
open PTOP.GuardSufficiencyBalancedSource PTOP.GuardSufficiencyColumnSparse
open PTOP.GuardSufficiencyS2
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 2048
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

theorem wide_read_embedding (x : M31) :
    limb ((algebraMap M31 WideE x).re) 0 = x := rfl

def interpolationDirection0 (d : Fin 22) : Four (B WideE) :=
  innerUnpack (n:=64) (Pi.single ⟨d.val,by omega⟩ 1)

def interpolationDirection1 (d : Fin 22) : B WideE :=
  Pi.single ⟨d.val,by omega⟩ 1

theorem fixed_interp0_nodes {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (d : Nat) (q : Fin 22) :
    algebraMap M31 WideE (interpolation c 0 d q) =
      lineBasis d (cheb (c.embedding (c.cx q))) := by
  rw [AddedGeometry.2.2.1 q,AddedNodeEmbedding,PTOP.LateRows.lineBasis_lift]
  simp only [interpolation,if_pos rfl,ite_true]
  rw [AddedNodeEmbedding,wide_read_embedding]

theorem fixed_interp1_nodes {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (d : Nat) (q : Fin 22) :
    algebraMap M31 WideE (interpolation c 1 d q) =
      lineBasis d (cheb (cheb (c.lx q))) := by
  have hf : c.node (4*(c.queries q/4)) = c.lx q := AddedGeometry.2.1 q 0
  rw [←lineBasis_four d (c.lx q),←hf,AddedNodeEmbedding,PTOP.LateRows.lineBasis_lift]
  have hn : (1 : Fin 2) ≠ 0 := by decide
  simp only [interpolation,if_neg hn]
  rw [AddedNodeEmbedding,wide_read_embedding]

theorem fixed_eval0_apply {Ch : Type} (c : Public Ch) (x : Four (B WideE)) (q : Fin 22) :
    Eval0 (physicalRow 0) c x q =
      lineEval (innerCoefficients x) (cheb (c.embedding (c.cx q))) := by
  simp only [Eval0,evaluation0,LinearMap.coe_mk,AddHom.coe_mk]

theorem fixed_eval0_entries {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (d : Fin 22) :
    Eval0 (physicalRow 0) c (interpolationDirection0 d) =
      fun q => algebraMap M31 WideE (interpolation c 0 d.val q) := by
  funext q
  rw [fixed_eval0_apply]
  simp only [interpolationDirection0,inner_unpack]
  rw [line_single,one_mul]
  exact (fixed_interp0_nodes c lineNode AddedNodeEmbedding AddedGeometry d.val q).symm

theorem fixed_eval1_entries {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (d : Fin 22) :
    Eval1 c (interpolationDirection1 d) =
      fun q => algebraMap M31 WideE (interpolation c 1 d.val q) := by
  funext q
  change lineEval (interpolationDirection1 d) _ = _
  unfold interpolationDirection1
  rw [line_single,one_mul]
  exact (fixed_interp1_nodes c lineNode AddedNodeEmbedding AddedGeometry d.val q).symm

def modelPrefix {Ch : Type} (c : Public Ch) : Source WideE →ₗ[WideE] Output WideE :=
  sourcePrefix c.alpha0 c.alpha1 (Eval0 (physicalRow 0) c) (Eval1 c)

#print axioms fixed_eval0_entries
#print axioms fixed_eval1_entries
end PTOP.GuardModel
