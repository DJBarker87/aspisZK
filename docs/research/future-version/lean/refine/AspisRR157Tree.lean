import AspisRR156Satisfier

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round157
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
open Round89 (cellCount)
attribute [local instance] Classical.propDecidable

/-- Position bytes and the call byte occupy disjoint salt coordinates. -/
def salt (base : Leaf) (i : Nat) : State := fun j =>
  if j.val = 0 then ⟨i % 256, Nat.mod_lt _ (by omega)⟩
  else if j.val = 1 then ⟨(i / 256) % 256, Nat.mod_lt _ (by omega)⟩
  else if j.val = 2 then ⟨(i / 65536) % 256, Nat.mod_lt _ (by omega)⟩
  else base.salt j

def indexedLeaf (base : Leaf) (position : Nat) (label root : State) : Leaf :=
  {Round89.uniformLeaf base position label root with salt := salt base position}

def indexedAddress (base : Leaf) (i : Nat) : Bytes := (indexedLeaf base i base.label base.root).address

def indexedValue (base : Leaf) (K : Bytes → State) : Nat → Nat → State
  | 0, i => K (indexedAddress base i)
  | n+1, i => K (Fixed.nodeAddress (indexedValue base K n (2*i)) (indexedValue base K n (2*i+1)))

def indexedLog (base : Leaf) (K : Bytes → State) : Nat → Nat → List (Bytes × State)
  | 0, i => [(indexedAddress base i,K (indexedAddress base i))]
  | n+1, i => indexedLog base K n (2*i) ++ indexedLog base K n (2*i+1) ++
      [(Fixed.nodeAddress (indexedValue base K n (2*i)) (indexedValue base K n (2*i+1)),indexedValue base K (n+1) i)]

def indexedProgram (base : Leaf) : Nat → Nat → Program Bytes State State
  | 0, i => .ask (indexedAddress base i) fun v => .done v
  | n+1, i => bind (indexedProgram base n (2*i)) fun a =>
      bind (indexedProgram base n (2*i+1)) fun b => .ask (Fixed.nodeAddress a b) fun v => .done v

def indexedBuild (base : Leaf) (K : Bytes → State) (root : State) :
    (n : Nat) → Nat → Nat → TreeBuild n
  | 0, i, off => .leaf off (indexedLeaf base i (indexedValue base K 0 i) root)
  | n+1, i, off => .node (off+cellCount n+cellCount n)
      (indexedBuild base K root n (2*i) off)
      (indexedBuild base K root n (2*i+1) (off+cellCount n)) (indexedValue base K (n+1) i)

def indexedEvents (base : Leaf) (K : Bytes → State) (root : State) :
    Nat → Nat → Nat → List SEvent
  | 0, i, off => [.commit .C1 (indexedLeaf base i (indexedValue base K 0 i) root)
      (indexedValue base K 0 i) false false (indexedValue base K 0 i,[])]
  | n+1, i, off => indexedEvents base K root n (2*i) off ++
      indexedEvents base K root n (2*i+1) (off+cellCount n) ++
      [.buildNode base.instanceId .C1 n i
        (indexedBuild base K root n (2*i) off).event
        (indexedBuild base K root n (2*i+1) (off+cellCount n)).event
        (indexedValue base K n (2*i)) (indexedValue base K n (2*i+1)) (indexedValue base K (n+1) i)
        false false (indexedValue base K (n+1) i,[])]

theorem indexed_leaf_source (base : Leaf) (i : Nat) (label root : State) :
    SourceLeaf .C1 (indexedLeaf base i label root) := ⟨rfl,List.length_replicate ..⟩

theorem indexed_leaf_address (base : Leaf) (i : Nat) (label root : State) :
    (indexedLeaf base i label root).address = indexedAddress base i := rfl

theorem indexed_eval (base : Leaf) (K : Bytes → State) (n i : Nat) :
    eval K (indexedProgram base n i) = (indexedLog base K n i,indexedValue base K n i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [indexedProgram,eval_bind,ih,eval,indexedLog,indexedValue,List.append_assoc]

theorem indexed_log_length (base : Leaf) (K : Bytes → State) (n i : Nat) :
    (indexedLog base K n i).length = cellCount n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [indexedLog,List.length_append,List.length_singleton,ih,cellCount]

theorem indexed_events_length (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : (indexedEvents base K root n i off).length = cellCount n := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih => simp only [indexedEvents,List.length_append,List.length_singleton,ih,cellCount]

theorem indexed_build_root (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : (indexedBuild base K root n i off).root = indexedValue base K n i := by
  cases n <;> rfl

theorem indexed_build_event (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : (indexedBuild base K root n i off).event + 1 = off+cellCount n := by
  cases n <;> simp only [indexedBuild,TreeBuild.event,cellCount] <;> omega

theorem indexed_raw_reads (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (x : Public) :
    allReads x ((indexedEvents base K root n i off).flatMap SEvent.erase) = indexedLog base K n i := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih =>
    simp only [indexedEvents,List.flatMap_append,allReads,List.flatMap_append] at ih ⊢
    simp only [ih,indexedLog,List.flatMap_cons,List.flatMap_nil,SEvent.erase,
      eventReads,Repaired.frameAddress,indexedValue,List.singleton_append]

theorem indexed_log_consistent (base : Leaf) (K : Bytes → State) (n i : Nat) :
    ∀ av ∈ indexedLog base K n i, av.2 = K av.1 := by
  simpa only [indexed_eval] using FS.eval_consistent K (indexedProgram base n i)

#print axioms indexed_leaf_source
#print axioms indexed_leaf_address
#print axioms indexed_eval
#print axioms indexed_log_length
#print axioms indexed_events_length
#print axioms indexed_build_root
#print axioms indexed_build_event
#print axioms indexed_raw_reads
#print axioms indexed_log_consistent
end AspisRR.Round157
end
