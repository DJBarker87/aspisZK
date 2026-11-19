import AspisRR156Satisfier

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
open Round89 (cellCount)
attribute [local instance] Classical.propDecidable

def indexedLeaf (σ : Leaf → Nat → State) (base : Leaf) (position : Nat) (label root : State) : Leaf :=
  {Round89.uniformLeaf base position label root with salt := σ base position}

def indexedAddress (σ : Leaf → Nat → State) (base : Leaf) (i : Nat) : Bytes := ((indexedLeaf σ) base i base.label base.root).address

def indexedValue (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) : Nat → Nat → State
  | 0, i => K ((indexedAddress σ) base i)
  | n+1, i => K (Fixed.nodeAddress ((indexedValue σ) base K n (2*i)) ((indexedValue σ) base K n (2*i+1)))

def indexedLog (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) : Nat → Nat → List (Bytes × State)
  | 0, i => [((indexedAddress σ) base i,K ((indexedAddress σ) base i))]
  | n+1, i => (indexedLog σ) base K n (2*i) ++ (indexedLog σ) base K n (2*i+1) ++
      [(Fixed.nodeAddress ((indexedValue σ) base K n (2*i)) ((indexedValue σ) base K n (2*i+1)),(indexedValue σ) base K (n+1) i)]

def indexedProgram (σ : Leaf → Nat → State) (base : Leaf) : Nat → Nat → Program Bytes State State
  | 0, i => .ask ((indexedAddress σ) base i) fun v => .done v
  | n+1, i => bind ((indexedProgram σ) base n (2*i)) fun a =>
      bind ((indexedProgram σ) base n (2*i+1)) fun b => .ask (Fixed.nodeAddress a b) fun v => .done v

def indexedBuild (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) :
    (n : Nat) → Nat → Nat → TreeBuild n
  | 0, i, off => .leaf off ((indexedLeaf σ) base i ((indexedValue σ) base K 0 i) root)
  | n+1, i, off => .node (off+cellCount n+cellCount n)
      ((indexedBuild σ) base K root n (2*i) off)
      ((indexedBuild σ) base K root n (2*i+1) (off+cellCount n)) ((indexedValue σ) base K (n+1) i)

def indexedEvents (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) :
    Nat → Nat → Nat → List SEvent
  | 0, i, off => [.commit .C1 ((indexedLeaf σ) base i ((indexedValue σ) base K 0 i) root)
      ((indexedValue σ) base K 0 i) false false ((indexedValue σ) base K 0 i,[])]
  | n+1, i, off => (indexedEvents σ) base K root n (2*i) off ++
      (indexedEvents σ) base K root n (2*i+1) (off+cellCount n) ++
      [.buildNode base.instanceId .C1 n i
        ((indexedBuild σ) base K root n (2*i) off).event
        ((indexedBuild σ) base K root n (2*i+1) (off+cellCount n)).event
        ((indexedValue σ) base K n (2*i)) ((indexedValue σ) base K n (2*i+1)) ((indexedValue σ) base K (n+1) i)
        false false ((indexedValue σ) base K (n+1) i,[])]

theorem indexed_leaf_source (σ : Leaf → Nat → State) (base : Leaf) (i : Nat) (label root : State) :
    SourceLeaf .C1 ((indexedLeaf σ) base i label root) := ⟨rfl,List.length_replicate ..⟩

theorem indexed_leaf_address (σ : Leaf → Nat → State) (base : Leaf) (i : Nat) (label root : State) :
    ((indexedLeaf σ) base i label root).address = (indexedAddress σ) base i := rfl

theorem indexed_eval (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    eval K ((indexedProgram σ) base n i) = ((indexedLog σ) base K n i,(indexedValue σ) base K n i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [(indexedProgram σ),eval_bind,ih,eval,(indexedLog σ),(indexedValue σ),List.append_assoc]

theorem indexed_log_length (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    ((indexedLog σ) base K n i).length = cellCount n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [(indexedLog σ),List.length_append,List.length_singleton,ih,cellCount]

theorem indexed_events_length (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : ((indexedEvents σ) base K root n i off).length = cellCount n := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih => simp only [(indexedEvents σ),List.length_append,List.length_singleton,ih,cellCount]

theorem indexed_build_root (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : ((indexedBuild σ) base K root n i off).root = (indexedValue σ) base K n i := by
  cases n <;> rfl

theorem indexed_build_event (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : ((indexedBuild σ) base K root n i off).event + 1 = off+cellCount n := by
  cases n <;> simp only [(indexedBuild σ),TreeBuild.event,cellCount] <;> omega

theorem indexed_raw_reads (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (x : Public) :
    allReads x (((indexedEvents σ) base K root n i off).flatMap SEvent.erase) = (indexedLog σ) base K n i := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih =>
    simp only [(indexedEvents σ),List.flatMap_append,allReads,List.flatMap_append] at ih ⊢
    simp only [ih,(indexedLog σ),List.flatMap_cons,List.flatMap_nil,SEvent.erase,
      eventReads,Repaired.frameAddress,(indexedValue σ),List.singleton_append]

theorem indexed_log_consistent (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    ∀ av ∈ (indexedLog σ) base K n i, av.2 = K av.1 := by
  simpa only [(indexed_eval σ)] using FS.eval_consistent K ((indexedProgram σ) base n i)

#print axioms indexed_leaf_source
#print axioms indexed_leaf_address
#print axioms indexed_eval
#print axioms indexed_log_length
#print axioms indexed_events_length
#print axioms indexed_build_root
#print axioms indexed_build_event
#print axioms indexed_raw_reads
#print axioms indexed_log_consistent
end AspisRR.Round163Core
end
