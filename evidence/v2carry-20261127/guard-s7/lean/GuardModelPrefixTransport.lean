import GuardModelCorrectedStatement
import GuardModelPrefixRank
import GuardModelRoundSource
import GuardModelFamilyTails
import GuardModelReducedSources
import GuardModelEarlyMap
import GuardModelSemanticCell
import GuardModelGuardBindings

/-! Exact named-prefix transport before the aggregate-rank consumer. No
source equation premise is retained: modelPrefix is its defining map. -/
noncomputable section
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencyBalancedSource
open PTOP.GuardSufficiencyS2
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

theorem modelPrefix_function {Ch : Type} (c : Public Ch) :
    modelPrefix c = sourcePrefix c.alpha0 c.alpha1 (Eval0 (physicalRow 0) c) (Eval1 c) := rfl

theorem fixed_guard_tail0_sourcePrefix {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (NodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (Geometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (passed : guard4Fixed c)
    (ch : Fin 3) (d : Fin 234) :
    sourcePrefix c.alpha0 c.alpha1 (Eval0 (physicalRow 0) c) (Eval1 c)
      (guardTailDirection0 c ch d) = 0 := by
  rw [←modelPrefix_function c]
  exact fixed_guard_tail0_prefix c lineNode NodeEmbedding Geometry passed ch d

theorem fixed_guard_tail1_sourcePrefix {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (NodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (Geometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (passed : guard4Fixed c)
    (ch : Fin 3) (d : Fin 42) :
    sourcePrefix c.alpha0 c.alpha1 (Eval0 (physicalRow 0) c) (Eval1 c)
      (guardTailDirection1 c ch d) = 0 := by
  rw [←modelPrefix_function c]
  exact fixed_guard_tail1_prefix c lineNode NodeEmbedding Geometry passed ch d

#print axioms modelPrefix_function
#print axioms fixed_guard_tail0_sourcePrefix
#print axioms fixed_guard_tail1_sourcePrefix
end PTOP.GuardModel

/-! Statement and axiom audit of accepted current-source model claims only. -/
namespace PTOP.GuardModel
#check @ModelTargetFixed
#print axioms ModelTargetFixed
#check @IssuedTargetFixed
#print axioms IssuedTargetFixed
#check @fixed_prefix_rank196
#print axioms fixed_prefix_rank196
#check @fixed_round_map
#print axioms fixed_round_map
#check @fixed_family0_tail_entries
#print axioms fixed_family0_tail_entries
#check @fixed_family1_tail_entries
#print axioms fixed_family1_tail_entries
#check @fixed_reduced0_prefix_zero
#print axioms fixed_reduced0_prefix_zero
#check @fixed_reduced1_prefix_zero
#print axioms fixed_reduced1_prefix_zero
#check @fixed_reduced0_tail
#print axioms fixed_reduced0_tail
#check @fixed_reduced1_tail
#print axioms fixed_reduced1_tail
#check @modelEarlyMap_kernel
#print axioms modelEarlyMap_kernel
#check @fixed_polyCoefficient
#print axioms fixed_polyCoefficient
#check @fixed_guard_tail0_prefix
#print axioms fixed_guard_tail0_prefix
#check @fixed_guard_tail1_prefix
#print axioms fixed_guard_tail1_prefix
#check @fixed_guard_tail0_entry
#print axioms fixed_guard_tail0_entry
#check @fixed_guard_tail1_entry
#print axioms fixed_guard_tail1_entry
#print ModelTargetFixed
end PTOP.GuardModel
