import AspisRR177Kernel

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round177.Tree
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open Round176.HashTree
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean Round163Core.indexedValue

/-- Fixed occurrences of the left-child guards. No sampled value chooses
an index in this list, and the published root is never selected. -/
def childCells : (tree : Round176.HashTree) → List (Cell tree)
  | .leaf _ => []
  | .node l r => (childCells l).map Sum.inl ++
      (childCells r).map (fun i => Sum.inr (Sum.inl i)) ++ [Sum.inl (rootCell l)]

def childValues : (tree : Round176.HashTree) → Samples tree → List State
  | .leaf _,_ => []
  | .node l r,s => childValues l s.1 ++ childValues r s.2.1 ++ [sampleRoot l s.1]

theorem child_cells_projection (tree : Round176.HashTree) (s : Samples tree) :
    childValues tree s = (childCells tree).map (coordinates tree s) := by
  induction tree with
  | leaf _ => rfl
  | node l r il ir =>
    change childValues l s.1 ++ childValues r s.2.1 ++ [sampleRoot l s.1] =
      (((childCells l).map (fun i => (Sum.inl i : Cell l ⊕ (Cell r ⊕ Unit)))) ++
        (childCells r).map (fun i => Sum.inr (Sum.inl i)) ++ [Sum.inl (rootCell l)]).map
        (fun i => Sum.elim (coordinates l s.1)
          (Sum.elim (coordinates r s.2.1) (fun _ => s.2.2)) i)
    simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,
      Function.comp_def,Sum.elim_inl,Sum.elim_inr,il,ir,root_coordinate]

theorem child_cells_no_root (tree : Round176.HashTree) : rootCell tree ∉ childCells tree := by
  cases tree with
  | leaf _ => exact List.not_mem_nil
  | node l r =>
    change (Sum.inr (Sum.inr ()) : Cell l ⊕ (Cell r ⊕ Unit)) ∉
      ((childCells l).map (fun i => (Sum.inl i : Cell l ⊕ (Cell r ⊕ Unit)))) ++
        (childCells r).map (fun i => Sum.inr (Sum.inl i)) ++ [Sum.inl (rootCell l)]
    simp only [List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,
      or_false,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,exists_false,or_self,not_false_eq_true]


theorem child_cells_count (tree : Round176.HashTree) :
    (childCells tree).length + tree.leaves.length = tree.cells := by
  induction tree with
  | leaf _ => rfl
  | node l r il ir =>
    dsimp only [childCells,leaves,cells,Cell]
    simp only [List.length_append,List.length_map,List.length_singleton]
    omega

/-- The entire old evaluated child-guard list, at every height, is the
projection at these fixed syntactic occurrence coordinates. -/
theorem indexed_child_coordinates (σ : PVSim.Round23.Leaf → Nat → State)
    (b : PVSim.Round23.Leaf) (H : Bytes → State) (n i : Nat) :
    Round174.childGuards σ b H n i =
      (childCells (perfect n i)).map (coordinates (perfect n i)
        (evaluated (Round163Core.indexedAddress σ b) H (perfect n i))) := by
  rw [← child_cells_projection]
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [Round174.childGuards,perfect,childValues,evaluated,ih,evaluated_root,perfect_value]

/-- The single-tree product law can be fed directly to a complete-view test
of the evaluated guard coordinates, with its original fresh indicator. -/
theorem fresh_guard_coordinate_law (σ : PVSim.Round23.Leaf → Nat → State)
    (b : PVSim.Round23.Leaf) (n i : Nat) (base : Table Bytes State)
    (score : View Bytes State State → ℚ) :
    lazyMean (Round163Core.indexedProgram σ b n i) base
      (fun r => if Round171.FreshLog base r.1 then score r else 0) =
      mean (fun values : Cell (perfect n i) → State =>
        let s := ofCoordinates (perfect n i) values
        let r := (sampleLog (Round163Core.indexedAddress σ b) (perfect n i) s,
          values (rootCell (perfect n i)))
        if Round171.FreshLog base r.1 then score r else 0) := by
  rw [← perfect_program]
  have law := fresh_coordinate_law (Round163Core.indexedAddress σ b) (perfect n i) base score
  convert law using 2
  funext values
  have root := root_coordinate (perfect n i) (ofCoordinates (perfect n i) values)
  rw [ofCoordinates_inverse] at root
  rw [root]

#print axioms child_cells_projection
#print axioms child_cells_no_root
#print axioms child_cells_count
#print axioms indexed_child_coordinates
#print axioms fresh_guard_coordinate_law
end AspisRR.Round177.Tree
end
