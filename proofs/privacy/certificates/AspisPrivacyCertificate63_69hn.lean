import AspisPrivacyCertificate63_69hg
import AspisPrivacyCertificate63_65v1
noncomputable section
namespace PTOP.AspisPrivacyCertificate62
open PTOP.ComposeFactor38P
open PTOP.ComposeTerminal31P PTOP.ComposeFactor33P PTOP.ComposeWidths35P PTOP.ComposeSeparation36sP
open PTOP.AspisPrivacyCertificate50P PTOP.AspisPrivacyCertificate56aP PTOP.AspisPrivacyCertificate56gP
open PTOP.AspisPrivacyCertificate56dP
open PTOP.AspisPrivacyCertificate57aP PTOP.AspisPrivacyCertificate57cP PTOP.AspisPrivacyCertificate57fP
open AspisV8R19.MemoizedProgramLaw
open AspisRR.Fixed
open PVSim PVSim.Causal PVSim.Prelude
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
attribute [local instance] Classical.propDecidable Classical.decEq
set_option autoImplicit false
set_option maxRecDepth 4096
attribute [local irreducible] sourceHash35 guarded33 sim62
/-- The exact designated predecessor address for an original forest point:
the leaf salt, or the left child at the preceding level. -/
def forestOperandAddress69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : ForestPoint36s H s store domain) : Bytes :=
  if p.level = 0 then forestSaltAddress35 p.source.forest p.index
  else forestAddress35 H p.source.forest (p.level-1) (2*p.index)

/-- Domain membership uses only the original forest geometry. -/
theorem forest_operand_domain69 {C D : Type} {H : Hash} {s : CallInputs21 C D} {store : Store}
    {domain : Set Bytes} (p : ForestPoint36s H s store domain) : forestOperandAddress69 p ∈ domain := by
  by_cases leaf_added : p.level = 0
  · simp only [forestOperandAddress69,leaf_added,ite_true]
    exact p.source.reads.1 p.index (by simpa only [leaf_added] using p.indexBound)
  · obtain ⟨level,level_added⟩ := Nat.exists_eq_succ_of_ne_zero leaf_added
    have height_added : level < 18 := by have bound_added := p.levelBound; omega
    have child_added := (child_bounds35 18 level p.index height_added
      (by simpa only [level_added] using p.indexBound)).1
    simp only [forestOperandAddress69,level_added,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    exact p.source.reads.2 level (by omega) (2*p.index) child_added

/-- Forest windows attach to the exact designated predecessor in the
original domain. No equality of answers, payloads, forests or outputs is
assumed. The original point supplies all geometric/domain facts. -/
theorem forest_window_predecessor69 {C D : Type} (H : Hash) (s : CallInputs21 C D)
    (store : Store) (domain : Set Bytes) (guard_added : sourcePublicCheck s.publicInput = true)
    (p : ForestPoint36s H s store domain) :
    windows56 s.publicInput.pubBytes.length (forestPointAddress36s p) = [H (forestOperandAddress69 p)] ∧
      forestOperandAddress69 p ∈ domain := by
  refine ⟨?_,forest_operand_domain69 p⟩
  have pw_added := (public_guard35 s.publicInput guard_added).1
  have shape_added := forest_point_shape36s H s store domain p
  rw [windows_of_kind56 _ _ _ pw_added shape_added]
  by_cases leaf_added : p.level = 0
  · have kind_added : forestPointKind36s p = treeKind36s p.source.tree := by
      simp only [forestPointKind36s,leaf_added,ite_true]
    rw [kind_added,winOff_leaf56]
    have bound_added : p.index < PModel.width 18 0 := by
      simpa only [leaf_added] using p.indexBound
    have address_added : forestPointAddress36s p = saltedLeafAddress (treeTag36s p.source.tree)
        (p.source.forest.payload p.index) (H (forestSaltAddress35 p.source.forest p.index)) := by
      simp only [forestPointAddress36s,leaf_added,forestAddress35,p.source.tag]
    have width_added := p.source.payloadWidth p.index bound_added
    have salt_added := leaf_salt_read56 (treeTag36s p.source.tree) (p.source.forest.payload p.index)
      (H (forestSaltAddress35 p.source.forest p.index))
    rw [← width_added]
    simp only [Option.toList_some,List.map_cons,List.map_nil,forestOperandAddress69,leaf_added,ite_true]
    rw [address_added,salt_added]
  · obtain ⟨level,level_added⟩ := Nat.exists_eq_succ_of_ne_zero leaf_added
    have height_added : level < 18 := by have bound_added := p.levelBound; omega
    have child_added : 2*p.index < PModel.width 18 level :=
      (child_bounds35 18 level p.index height_added (by simpa only [level_added] using p.indexBound)).1
    have kind_added : forestPointKind36s p = .parent := by
      simp only [forestPointKind36s,leaf_added,ite_false]
    rw [kind_added]
    have address_added : forestPointAddress36s p = nodeAddress
        (H (forestAddress35 H p.source.forest level (2*p.index)))
        (H (forestAddress35 H p.source.forest level (2*p.index+1))) := by
      rw [forestPointAddress36s,level_added]; rfl
    have operand_added : forestOperandAddress69 p = forestAddress35 H p.source.forest level (2*p.index) := by
      simp only [forestOperandAddress69,level_added,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    simp only [winOff56,Option.toList_some,List.map_cons,List.map_nil,operand_added]
    rw [address_added,parent_left_read56]
#print axioms forest_operand_domain69
#print axioms forest_window_predecessor69
end PTOP.AspisPrivacyCertificate62
