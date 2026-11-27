import AspisRR176TreeFresh

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round176
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
attribute [local irreducible] mean

/-- Chronological renewal composes while retaining the complete issued log. -/
theorem renewal_bind {I A X Y : Type} [Fintype A] [Nonempty A]
    (p : Program I A X) (next : X → Program I A Y) (score : View I A Y → ℚ) :
    Round171.renewalMean (bind p next) score =
      Round171.renewalMean p (fun r => Round171.renewalMean (next r.2)
        (fun s => score (r.1 ++ s.1,s.2))) := by
  induction p generalizing score with
  | done x => rfl
  | ask input tail ih =>
    simp only [AspisV8R19.OracleProgramOps.bind,Round171.renewalMean]
    apply mean_congr
    intro answer
    exact ih answer _

namespace HashTree

/-- One independently drawn answer per syntactic tree cell. -/
def Samples : HashTree → Type
  | .leaf _ => State
  | .node l r => Samples l × (Samples r × State)

instance samplesFintype : (tree : HashTree) → Fintype (Samples tree)
  | .leaf _ => inferInstanceAs (Fintype State)
  | .node l r => @instFintypeProd _ _ (samplesFintype l)
      (@instFintypeProd _ _ (samplesFintype r) inferInstance)

instance samplesNonempty : (tree : HashTree) → Nonempty (Samples tree)
  | .leaf _ => inferInstanceAs (Nonempty State)
  | .node l r => @instNonemptyProd _ _ (samplesNonempty l)
      (@instNonemptyProd _ _ (samplesNonempty r) inferInstance)

def sampleRoot : (tree : HashTree) → Samples tree → State
  | .leaf _,s => s
  | .node _ _,s => s.2.2

def sampleLog (leafAddress : Nat → Bytes) : (tree : HashTree) → Samples tree → List (Bytes × State)
  | .leaf i,s => [(leafAddress i,s)]
  | .node l r,s => sampleLog leafAddress l s.1 ++ sampleLog leafAddress r s.2.1 ++
      [(Fixed.nodeAddress (sampleRoot l s.1) (sampleRoot r s.2.1),s.2.2)]

def program (leafAddress : Nat → Bytes) : HashTree → Program Bytes State State
  | .leaf i => .ask (leafAddress i) fun value => .done value
  | .node l r => bind (program leafAddress l) fun left =>
      bind (program leafAddress r) fun right =>
        .ask (Fixed.nodeAddress left right) fun value => .done value

theorem program_eval (leafAddress : Nat → Bytes) (H : Bytes → State) (tree : HashTree) :
    eval H (program leafAddress tree) =
      ((tree.inputs leafAddress H).map (fun input => (input,H input)),tree.value leafAddress H) := by
  induction tree with
  | leaf i => rfl
  | node l r il ir =>
    simp only [program,eval_bind,il,ir,eval,inputs,nodes,List.map_append,List.map_cons,List.map_nil,
      address,value,List.append_assoc]

/-- Complete-view product law of the renewed honest tree. This is not
asserted for the original lazy tree without its freshness indicator. -/
theorem renewal_tree_law (leafAddress : Nat → Bytes) (tree : HashTree)
    (score : View Bytes State State → ℚ) :
    Round171.renewalMean (program leafAddress tree) score =
      mean (fun samples : Samples tree => score (sampleLog leafAddress tree samples,sampleRoot tree samples)) := by
  induction tree generalizing score with
  | leaf i => rfl
  | node l r il ir =>
    simp only [program,renewal_bind,il,ir,Round171.renewalMean]
    change _ = mean (fun pair : Samples l × (Samples r × State) =>
      score (sampleLog leafAddress l pair.1 ++ sampleLog leafAddress r pair.2.1 ++
        [(Fixed.nodeAddress (sampleRoot l pair.1) (sampleRoot r pair.2.1),pair.2.2)],pair.2.2))
    rw [mean_prod (fun (left : Samples l) (rest : Samples r × State) =>
      score (sampleLog leafAddress l left ++ sampleLog leafAddress r rest.1 ++
        [(Fixed.nodeAddress (sampleRoot l left) (sampleRoot r rest.1),rest.2)],rest.2))]
    apply mean_congr
    intro left
    rw [mean_prod (fun (right : Samples r) (root : State) =>
      score (sampleLog leafAddress l left ++ sampleLog leafAddress r right ++
        [(Fixed.nodeAddress (sampleRoot l left) (sampleRoot r right),root)],root))]
    apply mean_congr
    intro right
    apply mean_congr
    intro root
    rw [List.append_assoc]

/-- The exact original lazy tree, on its fresh subdistribution, equals
independent syntactic-cell draws with the same indicator and complete log. -/
theorem fresh_tree_law (leafAddress : Nat → Bytes) (tree : HashTree)
    (base : Table Bytes State) (score : View Bytes State State → ℚ) :
    lazyMean (program leafAddress tree) base
      (fun r => if Round171.FreshLog base r.1 then score r else 0) =
      mean (fun samples : Samples tree =>
        let r := (sampleLog leafAddress tree samples,sampleRoot tree samples)
        if Round171.FreshLog base r.1 then score r else 0) := by
  rw [Round171.fresh_log_law,renewal_tree_law]

/-- Dropping freshness costs no additional birthday term for a nonnegative
observable. This is unnormalized domination, with no posterior law claimed. -/
theorem fresh_tree_domination (leafAddress : Nat → Bytes) (tree : HashTree)
    (base : Table Bytes State) (score : View Bytes State State → ℚ)
    (nonneg : ∀ r, 0 ≤ score r) :
    lazyMean (program leafAddress tree) base
      (fun r => if Round171.FreshLog base r.1 then score r else 0) ≤
      mean (fun samples : Samples tree => score (sampleLog leafAddress tree samples,sampleRoot tree samples)) := by
  rw [← renewal_tree_law]
  exact Round171.fresh_log_domination _ base score nonneg

/-- This is the pre-existing indexed honest program, at every height. -/
theorem perfect_program (σ : PVSim.Round23.Leaf → Nat → State) (b : PVSim.Round23.Leaf)
    (n i : Nat) : program (Round163Core.indexedAddress σ b) (perfect n i) =
      Round163Core.indexedProgram σ b n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [perfect,program,ih,Round163Core.indexedProgram]

#print axioms program_eval
#print axioms renewal_tree_law
#print axioms fresh_tree_law
#print axioms fresh_tree_domination
#print axioms perfect_program
end HashTree
#print axioms renewal_bind
end AspisRR.Round176
end
