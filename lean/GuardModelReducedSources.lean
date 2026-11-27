import GuardModelFamilyTails

/-! The actual interpolation residuals are explicit source directions in the
prefix kernel, with exactly the corrected guard tail entries. -/
noncomputable section
open scoped BigOperators
namespace PTOP.GuardModel
open FieldInstance54 PTOP.GuardSufficiencyPrefix PTOP.GuardSufficiencyBalancedSource
set_option maxRecDepth 2048
set_option maxHeartbeats 800000

def reducedSource0 {Ch : Type} (c : Public Ch) (ch : Fin 3) (d : Fin 256) : Source WideE :=
  familySource0 c ch d - ∑ i : Fin 22,
    algebraMap M31 WideE ((interpolationMatrix c 0)⁻¹.mulVec (interpolation c 0 d.val) i) •
      familySource0 c ch ⟨i.val,by omega⟩

def reducedSource1 {Ch : Type} (c : Public Ch) (ch : Fin 3) (d : Fin 64) : Source WideE :=
  familySource1 c ch d - ∑ i : Fin 22,
    algebraMap M31 WideE ((interpolationMatrix c 1)⁻¹.mulVec (interpolation c 1 d.val) i) •
      familySource1 c ch ⟨i.val,by omega⟩

def fixed_reduced0_prefix_zero {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (passed : guard4Fixed c)
    (ch : Fin 3) (d : Fin 256) :=
  reduced_source_prefix_zero (f:=M31) (E:=WideE) (algebraMap M31 WideE) (modelPrefix c) (prefixInsert0 ch)
    (fun i : Fin 22 => interpolation c 0 i.val)
    (fun i : Fin 22 => familySource0 c ch ⟨i.val,by omega⟩)
    (fixed_both_interpolation_charts c passed).1
    (familySource0 c ch d) (interpolation c 0 d.val)
    (fun i => fixed_family0_prefix_entries c lineNode AddedNodeEmbedding AddedGeometry ch ⟨i.val,by omega⟩)
    (fixed_family0_prefix_entries c lineNode AddedNodeEmbedding AddedGeometry ch d)

def fixed_reduced1_prefix_zero {Ch : Type} (c : Public Ch) (lineNode : Nat → M31)
    (AddedNodeEmbedding : ∀ n, c.node n = algebraMap M31 WideE (lineNode n))
    (AddedGeometry : PTOP.SpecAttemptPivot.geo (physicalRow 0) c) (passed : guard4Fixed c)
    (ch : Fin 3) (d : Fin 64) :=
  reduced_source_prefix_zero (f:=M31) (E:=WideE) (algebraMap M31 WideE) (modelPrefix c) (prefixInsert1 ch)
    (fun i : Fin 22 => interpolation c 1 i.val)
    (fun i : Fin 22 => familySource1 c ch ⟨i.val,by omega⟩)
    (fixed_both_interpolation_charts c passed).2
    (familySource1 c ch d) (interpolation c 1 d.val)
    (fun i => fixed_family1_prefix_entries c lineNode AddedNodeEmbedding AddedGeometry ch ⟨i.val,by omega⟩)
    (fixed_family1_prefix_entries c lineNode AddedNodeEmbedding AddedGeometry ch d)

theorem fixed_reduced0_tail {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (ch : Fin 3) (d : Fin 256) :
    Tail (physicalRow 0) c (reducedSource0 c ch d) = reducedTailFixed c 0 ch d.val := by
  simp only [reducedSource0,familySource0,PTOP.GuardSufficiencyBalancedSource.Tail,map_sub,map_sum,map_smul,
    fixed_family0_tail_entries c AddedPivotExcluded AddedEmbedding,reducedTailFixed]

theorem fixed_reduced1_tail {Ch : Type} (c : Public Ch)
    (AddedPivotExcluded : physicalRow 0 ∉ c.inactive)
    (AddedEmbedding : c.embedding = algebraMap QM31 WideE) (ch : Fin 3) (d : Fin 64) :
    Tail (physicalRow 0) c (reducedSource1 c ch d) = reducedTailFixed c 1 ch d.val := by
  simp only [reducedSource1,familySource1,PTOP.GuardSufficiencyBalancedSource.Tail,map_sub,map_sum,map_smul,
    fixed_family1_tail_entries c AddedPivotExcluded AddedEmbedding,reducedTailFixed]

#print axioms fixed_reduced0_prefix_zero
#print axioms fixed_reduced1_prefix_zero
#print axioms fixed_reduced0_tail
#print axioms fixed_reduced1_tail
end PTOP.GuardModel
