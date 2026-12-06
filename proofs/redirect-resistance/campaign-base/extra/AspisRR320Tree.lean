import AspisRR163Published
import AspisRRSalt46Grammar
import AspisRRKS23Auth

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round320
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
open Round89 (cellCount)
attribute [local instance] Classical.propDecidable

abbrev NodeAddress := State → State → Bytes
abbrev indexedLeaf := Round163Core.indexedLeaf
abbrev indexedAddress := Round163Core.indexedAddress

def item29Node : NodeAddress := RoundKS9.nodeC 0xFF

theorem item29_node_eq (l r : State) :
    item29Node l r = RoundKS23.node (fun i => if i = 0 then l else r) := by
  simp [item29Node, RoundKS23.node]

theorem item29_node_injective (l r l' r' : State)
    (h : item29Node l r = item29Node l' r') : l = l' ∧ r = r' := by
  rw [item29_node_eq, item29_node_eq] at h
  have hs := RoundKS23.node_injective h
  exact ⟨by simpa using congrFun hs 0, by simpa using congrFun hs 1⟩

theorem item29_node_length (l r : State) : (item29Node l r).length = 66 :=
  RoundKS9.nodeC_length _ _ _

theorem item29_node_separated : RoundKS9.NodeTagSeparated item29Node :=
  RoundKS9.nodeC_ff_separated

def indexedValue (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) : Nat → Nat → State
  | 0, i => K ((indexedAddress σ) base i)
  | n+1, i => K (node ((indexedValue node σ) base K n (2*i)) ((indexedValue node σ) base K n (2*i+1)))

def indexedLog (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) : Nat → Nat → List (Bytes × State)
  | 0, i => [((indexedAddress σ) base i,K ((indexedAddress σ) base i))]
  | n+1, i => (indexedLog node σ) base K n (2*i) ++ (indexedLog node σ) base K n (2*i+1) ++
      [(node ((indexedValue node σ) base K n (2*i)) ((indexedValue node σ) base K n (2*i+1)),(indexedValue node σ) base K (n+1) i)]

def indexedProgram (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) : Nat → Nat → Program Bytes State State
  | 0, i => .ask ((indexedAddress σ) base i) fun v => .done v
  | n+1, i => bind ((indexedProgram node σ) base n (2*i)) fun a =>
      bind ((indexedProgram node σ) base n (2*i+1)) fun b => .ask (node a b) fun v => .done v

def indexedBuild (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) :
    (n : Nat) → Nat → Nat → TreeBuild n
  | 0, i, off => .leaf off ((indexedLeaf σ) base i ((indexedValue node σ) base K 0 i) root)
  | n+1, i, off => .node (off+cellCount n+cellCount n)
      ((indexedBuild node σ) base K root n (2*i) off)
      ((indexedBuild node σ) base K root n (2*i+1) (off+cellCount n)) ((indexedValue node σ) base K (n+1) i)

def indexedEvents (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) :
    Nat → Nat → Nat → List SEvent
  | 0, i, off => [.commit .C1 ((indexedLeaf σ) base i ((indexedValue node σ) base K 0 i) root)
      ((indexedValue node σ) base K 0 i) false false ((indexedValue node σ) base K 0 i,[])]
  | n+1, i, off => (indexedEvents node σ) base K root n (2*i) off ++
      (indexedEvents node σ) base K root n (2*i+1) (off+cellCount n) ++
      [.buildNode base.instanceId .C1 n i
        ((indexedBuild node σ) base K root n (2*i) off).event
        ((indexedBuild node σ) base K root n (2*i+1) (off+cellCount n)).event
        ((indexedValue node σ) base K n (2*i)) ((indexedValue node σ) base K n (2*i+1)) ((indexedValue node σ) base K (n+1) i)
        false false ((indexedValue node σ) base K (n+1) i,[])]

theorem indexed_leaf_source (σ : Leaf → Nat → State) (base : Leaf) (i : Nat) (label root : State) :
    SourceLeaf .C1 ((indexedLeaf σ) base i label root) := ⟨rfl,List.length_replicate ..⟩

theorem indexed_leaf_address (σ : Leaf → Nat → State) (base : Leaf) (i : Nat) (label root : State) :
    ((indexedLeaf σ) base i label root).address = (indexedAddress σ) base i := rfl

theorem indexed_eval (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    eval K ((indexedProgram node σ) base n i) = ((indexedLog node σ) base K n i,(indexedValue node σ) base K n i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [indexedProgram,eval_bind,ih,eval,indexedLog,indexedValue,List.append_assoc]

theorem indexed_log_length (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    ((indexedLog node σ) base K n i).length = cellCount n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [indexedLog,List.length_append,List.length_singleton,ih,cellCount]

theorem indexed_events_length (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : ((indexedEvents node σ) base K root n i off).length = cellCount n := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih => simp only [indexedEvents,List.length_append,List.length_singleton,ih,cellCount]

theorem indexed_build_root (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : ((indexedBuild node σ) base K root n i off).root = (indexedValue node σ) base K n i := by
  cases n <;> rfl

theorem indexed_build_event (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : ((indexedBuild node σ) base K root n i off).event + 1 = off+cellCount n := by
  cases n <;> simp only [indexedBuild,TreeBuild.event,cellCount] <;> omega

theorem indexed_raw_reads (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (K : Bytes → State) (root : State) (n i off : Nat) (x : Public) :
    ((indexedEvents node σ) base K root n i off).flatMap (RoundSalt46.eventReads node x) =
      (indexedLog node σ) base K n i := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih =>
    simp only [indexedEvents, List.flatMap_append, ih, List.flatMap_cons,
      List.flatMap_nil, RoundSalt46.eventReads, indexedLog, indexedValue, List.append_nil]

theorem indexed_log_consistent (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    ∀ av ∈ (indexedLog node σ) base K n i, av.2 = K av.1 := by
  simpa only [(indexed_eval node σ)] using FS.eval_consistent K ((indexedProgram node σ) base n i)


theorem indexedValue_old (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    indexedValue Fixed.nodeAddress σ base K n i = Round163Core.indexedValue σ base K n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [indexedValue, Round163Core.indexedValue, ih]

theorem indexedLog_old (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    indexedLog Fixed.nodeAddress σ base K n i = Round163Core.indexedLog σ base K n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [indexedLog, Round163Core.indexedLog, ih, indexedValue_old]

theorem indexedProgram_old (σ : Leaf → Nat → State) (base : Leaf) (n i : Nat) :
    indexedProgram Fixed.nodeAddress σ base n i = Round163Core.indexedProgram σ base n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [indexedProgram, Round163Core.indexedProgram, ih]

theorem indexedBuild_old (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    indexedBuild Fixed.nodeAddress σ base K root n i off = Round163Core.indexedBuild σ base K root n i off := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih => simp only [indexedBuild, Round163Core.indexedBuild, ih, indexedValue_old]

theorem indexedEvents_old (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    indexedEvents Fixed.nodeAddress σ base K root n i off = Round163Core.indexedEvents σ base K root n i off := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih => simp only [indexedEvents, Round163Core.indexedEvents, ih, indexedValue_old, indexedBuild_old]

theorem indexedValue_salt (node : NodeAddress) (σ : Leaf → Nat → State) (base : Leaf)
    (K : Bytes → State) (n i : Nat) :
    indexedValue node σ base K n i =
      RoundSalt46.value node (fun j => indexedLeaf σ base j base.label base.root) K n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [indexedValue, RoundSalt46.value, ih]

#print axioms item29_node_eq
#print axioms item29_node_injective
#print axioms item29_node_length
#print axioms item29_node_separated
#print axioms indexed_leaf_source
#print axioms indexed_leaf_address
#print axioms indexed_eval
#print axioms indexed_log_length
#print axioms indexed_events_length
#print axioms indexed_build_root
#print axioms indexed_build_event
#print axioms indexed_raw_reads
#print axioms indexed_log_consistent
#print axioms indexedValue_old
#print axioms indexedLog_old
#print axioms indexedProgram_old
#print axioms indexedBuild_old
#print axioms indexedEvents_old
#print axioms indexedValue_salt
end AspisRR.Round320
end
