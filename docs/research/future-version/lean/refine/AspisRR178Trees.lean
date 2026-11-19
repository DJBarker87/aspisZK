import AspisRR178Partial
import AspisRR177Guards

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round178
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
namespace PartialTree
open Round176.HashTree

def Cell : Option State → Type
  | some _ => Unit
  | none => State
instance cellFinite : (v : Option State) → Fintype (Cell v)
  | some _ => inferInstanceAs (Fintype Unit)
  | none => inferInstanceAs (Fintype State)
instance cellNonempty : (v : Option State) → Nonempty (Cell v)
  | some _ => inferInstanceAs (Nonempty Unit)
  | none => inferInstanceAs (Nonempty State)
def answer : (v : Option State) → Cell v → State
  | some value,_ => value
  | none,value => value

theorem cell_law (v : Option State) (score : State → ℚ) :
    (match v with
     | some value => score value
     | none => mean score) =
      mean (fun s : Cell v => score (answer v s)) := by
  cases v with
  | none => rfl
  | some value => exact (mean_const (score value)).symm

def Samples (leafAddress : Nat → Bytes) (installed : Table Bytes State) : Round176.HashTree → Type
  | .leaf i => Cell (installed (leafAddress i))
  | .node l r => Samples leafAddress installed l × (Samples leafAddress installed r × State)
instance samplesFinite (a : Nat → Bytes) (t : Table Bytes State) :
    (tree : Round176.HashTree) → Fintype (Samples a t tree)
  | .leaf _ => cellFinite _
  | .node l r => @instFintypeProd _ _ (samplesFinite a t l)
      (@instFintypeProd _ _ (samplesFinite a t r) inferInstance)
instance samplesNonempty (a : Nat → Bytes) (t : Table Bytes State) :
    (tree : Round176.HashTree) → Nonempty (Samples a t tree)
  | .leaf _ => cellNonempty _
  | .node l r => @instNonemptyProd _ _ (samplesNonempty a t l)
      (@instNonemptyProd _ _ (samplesNonempty a t r) inferInstance)

def root (a : Nat → Bytes) (t : Table Bytes State) :
    (tree : Round176.HashTree) → Samples a t tree → State
  | .leaf i,s => answer (t (a i)) s
  | .node _ _,s => s.2.2

def log (a : Nat → Bytes) (t : Table Bytes State) :
    (tree : Round176.HashTree) → Samples a t tree → List (Bytes × State)
  | .leaf i,s => [(a i,answer (t (a i)) s)]
  | .node l r,s => log a t l s.1 ++ log a t r s.2.1 ++
      [(Fixed.nodeAddress (root a t l s.1) (root a t r s.2.1),s.2.2)]

/-- Only leaves can have installed answers. Every internal cell is drawn
independently; the freshness indicator later selects its logical first write. -/
theorem product_law (a : Nat → Bytes) (installed : Table Bytes State)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (tree : Round176.HashTree) (score : View Bytes State State → ℚ) :
    partialMean installed (program a tree) score =
      mean (fun s : Samples a installed tree => score (log a installed tree s,root a installed tree s)) := by
  induction tree generalizing score with
  | leaf i =>
    simp only [program,partialMean,log,root,Samples]
    convert cell_law (installed (a i)) (fun value => score ([(a i,value)],value)) using 1
    · cases installed (a i) <;> rfl
  | node l r il ir =>
    simp only [program,partial_bind,il,ir,partialMean,noParents]
    change _ = mean (fun pair : Samples a installed l × (Samples a installed r × State) =>
      score (log a installed l pair.1 ++ log a installed r pair.2.1 ++
        [(Fixed.nodeAddress (root a installed l pair.1) (root a installed r pair.2.1),pair.2.2)],pair.2.2))
    rw [mean_prod (fun (left : Samples a installed l) (rest : Samples a installed r × State) =>
      score (log a installed l left ++ log a installed r rest.1 ++
        [(Fixed.nodeAddress (root a installed l left) (root a installed r rest.1),rest.2)],rest.2))]
    apply mean_congr
    intro left
    rw [mean_prod (fun (right : Samples a installed r) (value : State) =>
      score (log a installed l left ++ log a installed r right ++
        [(Fixed.nodeAddress (root a installed l left) (root a installed r right),value)],value))]
    apply mean_congr
    intro right
    apply mean_congr
    intro value
    rw [List.append_assoc]

/-- Complete logs and both roots are retained. Installed eligible leaves
consume no randomness; the remaining tree cells have the product law on the
unnormalized partial-fresh branch, including between-tree alias exclusion. -/
theorem two_tree_law (a b : Nat → Bytes) (left right : Round176.HashTree)
    (installed current : Table Bytes State) (extension : Extends installed current)
    (noParents : ∀ l r, installed (Fixed.nodeAddress l r) = none)
    (score : View Bytes State (State × State) → ℚ) :
    let p := bind (program a left) fun l => bind (program b right) fun r => .done (l,r)
    lazyMean p current (fun r => if PartialFresh installed current r.1 then score r else 0) =
      mean (fun s : Samples a installed left × Samples b installed right =>
        let r := (log a installed left s.1 ++ log b installed right s.2,
          (root a installed left s.1,root b installed right s.2))
        if PartialFresh installed current r.1 then score r else 0) := by
  intro p
  rw [partial_fresh_law p installed current extension]
  simp only [p,partial_bind,product_law _ installed noParents,partialMean,List.append_nil]
  exact (mean_prod (fun (s : Samples a installed left) (t : Samples b installed right) =>
    if PartialFresh installed current (log a installed left s ++ log b installed right t) then
      score (log a installed left s ++ log b installed right t,
        (root a installed left s,root b installed right t)) else 0)).symm

#print axioms cell_law
#print axioms product_law
#print axioms two_tree_law
end PartialTree
end AspisRR.Round178
end
