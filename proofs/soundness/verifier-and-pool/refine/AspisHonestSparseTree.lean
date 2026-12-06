import AspisHonestSparseLevels
import AspisHonestSparseIndices

/-! The sparse constructor authenticates a single, query-independent full tree.
Layers are symbolic functions, never enumerated. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.HonestSparseTree
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisR1 AspisR1.OraclePortFrozenOrder AspisR1.OracleDecisionMultiTree
attribute [local instance] Classical.propDecidable

def layer (H : Bytes → State) (leaves : Nat → State) : Nat → Nat → State
  | 0, i => leaves i
  | n+1, i => H (BinMerkle32Path.nodeInput
      (children (layer H leaves n (2*i)) (layer H leaves n (2*i+1))))

def siblingIndex (i : Nat) : Nat := if i % 2 = 0 then i+1 else i-1

def live (value : Nat → State) (is : List Nat) : Live := is.map (fun i => (i,value i))

theorem live_indices (value : Nat → State) (is : List Nat) :
    (live value is).map Prod.fst = is := by
  simp only [live, List.map_map, Function.comp_def, List.map_id']

theorem parent (H : Bytes → State) (leaves : Nat → State) (n i : Nat) :
    H (BinMerkle32Path.nodeInput
      (if i % 2 = 0 then children (layer H leaves n i) (layer H leaves n (siblingIndex i))
        else children (layer H leaves n (siblingIndex i)) (layer H leaves n i))) =
      layer H leaves (n+1) (i/2) := by
  by_cases he : i % 2 = 0
  · have hi : i = 2*(i/2) := by omega
    simp only [he, ite_true, siblingIndex, layer]
    rw [← hi]
  · have hi : i = 2*(i/2)+1 := by omega
    have hs : i-1 = 2*(i/2) := by omega
    simp only [he, ite_false, siblingIndex, layer]
    rw [hs, ← hi]

theorem level_tree (H : Bytes → State) (leaves : Nat → State)
    (n fuel : Nat) (is : List Nat) :
    (HonestSparseLevel.construct H (fun i => layer H leaves n (siblingIndex i))
      fuel (live (layer H leaves n) is)).1 =
    live (layer H leaves (n+1)) (countLevel fuel is).1 := by
  induction fuel generalizing is with
  | zero => rfl
  | succ fuel ih =>
    cases is with
    | nil => rfl
    | cons i rest =>
      cases rest with
      | nil =>
        simp only [live, List.map_cons, List.map_nil, HonestSparseLevel.construct,
          countLevel, Bool.false_eq_true, ite_false]
        rw [parent H leaves n i]
        exact congrArg (List.cons (i/2, layer H leaves (n+1) (i/2))) (ih [])
      | cons j rest =>
        by_cases hp : paired i j
        · have he := hp.1
          have hj : j = i+1 := hp.2
          have hi : i = 2*(i/2) := by omega
          simp only [live, List.map_cons, HonestSparseLevel.construct, countLevel,
            decide_eq_true hp, ite_true, List.drop_succ_cons, List.drop_zero,
            List.head!_cons]
          have eq : H (BinMerkle32Path.nodeInput
              (children (layer H leaves n i) (layer H leaves n j))) =
              layer H leaves (n+1) (i/2) := by
            simp only [layer]
            rw [← hi, hj]
          rw [eq]
          exact congrArg (List.cons (i/2, layer H leaves (n+1) (i/2))) (ih rest)
        · simp only [live, List.map_cons, HonestSparseLevel.construct, countLevel,
            decide_eq_false hp, Bool.false_eq_true, ite_false]
          rw [parent H leaves n i]
          exact congrArg (List.cons (i/2, layer H leaves (n+1) (i/2))) (ih (j::rest))

#print axioms live_indices
#print axioms parent
#print axioms level_tree
end AspisRefine.HonestSparseTree
