import CausalCallFacts8

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public History)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin
attribute [local instance] Classical.propDecidable

/-- Lookup in a retained sequence, without a hash call. -/
theorem findSome_pick8 {A : Type} (xs : List Nat) (i : Nat) (f : Nat → A) (hi : i ∈ xs) :
    xs.findSome? (fun j => if i = j then some (f j) else none) = some (f i) := by
  induction xs with
  | nil => simp at hi
  | cons j js ih =>
      by_cases he : i = j
      · subst j; simp [List.findSome?]
      · have ht : i ∈ js := by simpa [he] using hi
        simpa [List.findSome?,he] using ih ht

/-- Each query leaf is read from the builder's retained leaf event. Height is
symbolic: no concrete height-18 tree is normalized. -/
theorem body_leaf_readback8 (x : Public) (H : Hash) (d : PModel.Input) (height i : Nat)
    (hi : i < PModel.width height 0) :
    leafData8 (bodyEvents3 x H d height) .C1 i =
      some ⟨0x71,d.payload i,d.salt i,PModel.leafWord x H d i⟩ := by
  unfold leafData8 bodyEvents3 PModel.closed
  simp only [List.findSome?_append,List.findSome?_map,PModel.leafEvent,PModel.leaf]
  have he := findSome_pick8 (List.range (PModel.width height 0)) i
    (fun j => OpenedLeaf8.mk 0x71 (d.payload j) (d.salt j) (PModel.leafWord x H d j))
    (List.mem_range.mpr hi)
  simp only [Function.comp_def,PModel.leafEvent,PModel.leaf,true_and]
  rw [he]
  rfl

/-- Leaf address/answer membership in the causal builder's actual read trace. -/
theorem body_leaf_received8 (x : Public) (H : Hash) (d : PModel.Input) (height i : Nat)
    (hi : i < PModel.width height 0) :
    (frameAddress x (.leaf 0x71 (d.payload i) (d.salt i)),PModel.leafWord x H d i) ∈
      (eval H (treeBodyCode3 x d height)).1 := by
  rw [treeCode_eval3]
  simp only [bodyEvents3,sreads_append]
  apply List.mem_append_left
  simp only [PModel.closed,sreads_append]
  apply List.mem_append_left
  rw [leaf_reads3]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

/-- At any parent level, both named child digests came from earlier leaf/node
slots. This names the corresponding actual query, not a new ask. -/
theorem body_parent_received8 (x : Public) (H : Hash) (d : PModel.Input)
    (height l i : Nat) (hl : l < height) (hi : i < PModel.width height (l+1)) :
    (frameAddress x (.node (PModel.foldRow x H d l (2*i))
        (PModel.foldRow x H d l (2*i+1))),PModel.foldRow x H d (l+1) i) ∈
      (eval H (treeBodyCode3 x d height)).1 := by
  rw [treeCode_eval3]
  simp only [bodyEvents3,sreads_append]
  apply List.mem_append_left
  simp only [PModel.closed,sreads_append]
  apply List.mem_append_right
  simp only [sreads,List.flatMap_assoc]
  apply List.mem_flatMap.mpr
  refine ⟨l,List.mem_range.mpr hl,?_⟩
  change _ ∈ sreads x ((List.range (PModel.width height (l+1))).map
    (PModel.nodeEvent x H d height l (PModel.foldRow x H d l)))
  rw [node_reads3]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

/-- Recompute a binary path from an already received leaf digest and sibling
answers. This is a mathematical hash expression; publicationCode8 remains done. -/
def recomputePath8 (x : Public) (H : Hash) : Nat → State → List State → State
  | _,v,[] => v
  | i,v,s::ss =>
      let next := if i % 2 = 0 then H (frameAddress x (.node v s))
        else H (frameAddress x (.node s v))
      recomputePath8 x H (i/2) next ss

def rowSiblings8 (row : Nat → PModel.Row) : Nat → Nat → Nat → List State
  | 0,_,_ => []
  | n+1,l,i => row l (siblingIndex8 i) :: rowSiblings8 row n (l+1) (i/2)

theorem row_step8 (x : Public) (H : Hash) (d : PModel.Input) (l i : Nat) :
    (if i % 2 = 0 then
      H (frameAddress x (.node (PModel.foldRow x H d l i)
        (PModel.foldRow x H d l (siblingIndex8 i))))
    else H (frameAddress x (.node (PModel.foldRow x H d l (siblingIndex8 i))
      (PModel.foldRow x H d l i)))) = PModel.foldRow x H d (l+1) (i/2) := by
  have hm := Nat.mod_lt i (by omega : 0 < 2)
  have hd := Nat.mod_add_div i 2
  by_cases he : i % 2 = 0
  · have hi : 2*(i/2) = i := by omega
    simp [he,siblingIndex8,PModel.foldRow,PModel.parentRow,hi]
  · have hmod : i % 2 = 1 := by omega
    have hleft : 2*(i/2) = i-1 := by omega
    have hright : 2*(i/2)+1 = i := by omega
    have hend : i-1+1 = i := by omega
    simp [he,siblingIndex8,PModel.foldRow,PModel.parentRow,hleft,hend]

theorem recompute_row_path8 (x : Public) (H : Hash) (d : PModel.Input)
    (fuel l i : Nat) :
    recomputePath8 x H i (PModel.foldRow x H d l i)
      (rowSiblings8 (PModel.foldRow x H d) fuel l i) =
        PModel.foldRow x H d (l+fuel) (i / 2^fuel) := by
  induction fuel generalizing l i with
  | zero => simp [rowSiblings8,recomputePath8]
  | succ n ih =>
      simp only [rowSiblings8,recomputePath8,row_step8]
      rw [ih]
      congr 1
      · omega
      · simp [Nat.pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm]

theorem recompute_root8 (x : Public) (H : Hash) (d : PModel.Input) (height i : Nat)
    (hi : i < 2^height) :
    recomputePath8 x H i (PModel.leafWord x H d i)
      (rowSiblings8 (PModel.foldRow x H d) height 0 i) = PModel.foldRow x H d height 0 := by
  change recomputePath8 x H i (PModel.foldRow x H d 0 i) _ = _
  simpa only [Nat.zero_add,Nat.div_eq_of_lt hi] using recompute_row_path8 x H d height 0 i

#print axioms body_leaf_readback8
#print axioms body_leaf_received8
#print axioms body_parent_received8
#print axioms recompute_root8
end PVSim.Causal
end
