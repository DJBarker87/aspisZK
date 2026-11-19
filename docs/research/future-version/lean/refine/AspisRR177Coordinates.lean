import AspisRR176CampaignFresh
import AspisRR174Continuation

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round177
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

namespace Tree
open Round176.HashTree

/-- Occurrences, so two equal syntactic subtrees still have different cells. -/
@[reducible] def Cell : Round176.HashTree → Type
  | .leaf _ => Unit
  | .node l r => Cell l ⊕ (Cell r ⊕ Unit)

instance cellFintype : (tree : Round176.HashTree) → Fintype (Cell tree)
  | .leaf _ => inferInstanceAs (Fintype Unit)
  | .node l r => @instFintypeSum _ _ (cellFintype l)
      (@instFintypeSum _ _ (cellFintype r) inferInstance)

instance cellNonempty : (tree : Round176.HashTree) → Nonempty (Cell tree)
  | .leaf _ => inferInstanceAs (Nonempty Unit)
  | .node _ _ => ⟨Sum.inr (Sum.inr ())⟩

def rootCell : (tree : Round176.HashTree) → Cell tree
  | .leaf _ => ()
  | .node _ _ => .inr (.inr ())

def coordinates : (tree : Round176.HashTree) → Samples tree → Cell tree → State
  | .leaf _,s,_ => s
  | .node l _,s,.inl i => coordinates l s.1 i
  | .node _ r,s,.inr (.inl i) => coordinates r s.2.1 i
  | .node _ _,s,.inr (.inr _) => s.2.2

def ofCoordinates : (tree : Round176.HashTree) → (Cell tree → State) → Samples tree
  | .leaf _,v => v ()
  | .node l r,v => (ofCoordinates l (fun i => v (.inl i)),
      ofCoordinates r (fun i => v (.inr (.inl i))),v (.inr (.inr ())))

theorem coordinates_inverse (tree : Round176.HashTree) (s : Samples tree) :
    ofCoordinates tree (coordinates tree s) = s := by
  induction tree with
  | leaf _ => rfl
  | node l r il ir =>
    rcases s with ⟨sl,sr,root⟩
    simp only [ofCoordinates,coordinates,il,ir]
    rfl

theorem ofCoordinates_inverse (tree : Round176.HashTree) (v : Cell tree → State) :
    coordinates tree (ofCoordinates tree v) = v := by
  induction tree with
  | leaf _ => funext i; cases i; rfl
  | node l r il ir =>
    funext i
    rcases i with i | (i | i)
    · exact congrFun (il (fun j => v (.inl j))) i
    · exact congrFun (ir (fun j => v (.inr (.inl j)))) i
    · cases i; rfl

def coordinateEquiv (tree : Round176.HashTree) : Samples tree ≃ (Cell tree → State) where
  toFun := coordinates tree
  invFun := ofCoordinates tree
  left_inv := coordinates_inverse tree
  right_inv := ofCoordinates_inverse tree

theorem root_coordinate (tree : Round176.HashTree) (s : Samples tree) :
    coordinates tree s (rootCell tree) = sampleRoot tree s := by
  cases tree <;> rfl

theorem cell_card (tree : Round176.HashTree) : Fintype.card (Cell tree) = tree.cells := by
  induction tree with
  | leaf _ => rfl
  | node l r il ir => simp only [Cell,Fintype.card_sum,Fintype.card_unit,il,ir,cells]; omega

/-- Recover the sampled value at every occurrence from an actual oracle run. -/
def evaluated (leafAddress : Nat → Bytes) (H : Bytes → State) :
    (tree : Round176.HashTree) → Samples tree
  | .leaf i => H (leafAddress i)
  | .node l r => (evaluated leafAddress H l,evaluated leafAddress H r,
      H (Fixed.nodeAddress (l.value leafAddress H) (r.value leafAddress H)))

theorem evaluated_root (leafAddress : Nat → Bytes) (H : Bytes → State)
    (tree : Round176.HashTree) : sampleRoot tree (evaluated leafAddress H tree) =
      tree.value leafAddress H := by cases tree <;> rfl

theorem evaluated_log (leafAddress : Nat → Bytes) (H : Bytes → State)
    (tree : Round176.HashTree) : sampleLog leafAddress tree (evaluated leafAddress H tree) =
      (eval H (program leafAddress tree)).1 := by
  rw [program_eval]
  induction tree with
  | leaf _ => rfl
  | node l r il ir =>
    simp only [sampleLog,evaluated,evaluated_root,inputs,nodes,List.map_append,
      List.map_cons,List.map_nil] at *
    rw [il,ir]
    rfl

/-- This is an exact product law at occurrence coordinates. Freshness stays
inside the score; no posterior uniformity is asserted. -/
theorem fresh_coordinate_law (leafAddress : Nat → Bytes) (tree : Round176.HashTree)
    (base : Table Bytes State) (score : View Bytes State State → ℚ) :
    lazyMean (program leafAddress tree) base
      (fun r => if Round171.FreshLog base r.1 then score r else 0) =
      mean (fun values : Cell tree → State =>
        let s := ofCoordinates tree values
        let r := (sampleLog leafAddress tree s,sampleRoot tree s)
        if Round171.FreshLog base r.1 then score r else 0) := by
  rw [fresh_tree_law]
  exact (mean_equiv (coordinateEquiv tree).symm _).symm

#print axioms coordinates_inverse
#print axioms ofCoordinates_inverse
#print axioms root_coordinate
#print axioms cell_card
#print axioms evaluated_root
#print axioms evaluated_log
#print axioms fresh_coordinate_law
end Tree
end AspisRR.Round177
end
