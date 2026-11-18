import AspisRR89SourceHeights
import AspisRR87ReplayGuard

/-! Symbolic complete-tree construction. No concrete height18 tree is reduced.
This file is construction infrastructure; it is NOT the joint satisfier. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round89
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84
attribute [local instance] Classical.propDecidable

def cellCount : Nat → Nat
  | 0 => 1
  | n+1 => cellCount n + cellCount n + 1

def uniformLeaf (base : Leaf) (position : Nat) (label root : State) : Leaf :=
  {base with position := position, tag := treeTag .C1,
    payload := List.replicate 480 0, label := label, root := root}

def uniformAddress (base : Leaf) : Bytes := (uniformLeaf base 0 base.label base.root).address

def uniformValue (base : Leaf) (K : Bytes → State) : Nat → State
  | 0 => K (uniformAddress base)
  | n+1 => K (Fixed.nodeAddress (uniformValue base K n) (uniformValue base K n))

def uniformLog (base : Leaf) (K : Bytes → State) : Nat → List (Bytes × State)
  | 0 => [(uniformAddress base,K (uniformAddress base))]
  | n+1 => uniformLog base K n ++ uniformLog base K n ++
      [(Fixed.nodeAddress (uniformValue base K n) (uniformValue base K n),uniformValue base K (n+1))]

def uniformProgram (base : Leaf) : Nat → Program Bytes State State
  | 0 => .ask (uniformAddress base) fun v => .done v
  | n+1 => bind (uniformProgram base n) fun a =>
      bind (uniformProgram base n) fun b => .ask (Fixed.nodeAddress a b) fun v => .done v

def uniformBuild (base : Leaf) (K : Bytes → State) (root : State) :
    (n : Nat) → Nat → Nat → TreeBuild n
  | 0, i, off => .leaf off (uniformLeaf base i (uniformValue base K 0) root)
  | n+1, i, off => .node (off+cellCount n+cellCount n)
      (uniformBuild base K root n (2*i) off)
      (uniformBuild base K root n (2*i+1) (off+cellCount n)) (uniformValue base K (n+1))

def uniformEvents (base : Leaf) (K : Bytes → State) (root : State) :
    Nat → Nat → Nat → List SEvent
  | 0, i, off => [.commit .C1 (uniformLeaf base i (uniformValue base K 0) root)
      (uniformValue base K 0) false false (uniformValue base K 0,[])]
  | n+1, i, off => uniformEvents base K root n (2*i) off ++
      uniformEvents base K root n (2*i+1) (off+cellCount n) ++
      [.buildNode base.instanceId .C1 n i
        (uniformBuild base K root n (2*i) off).event
        (uniformBuild base K root n (2*i+1) (off+cellCount n)).event
        (uniformValue base K n) (uniformValue base K n) (uniformValue base K (n+1))
        false false (uniformValue base K (n+1),[])]

theorem uniform_leaf_source (base : Leaf) (i : Nat) (label root : State) :
    SourceLeaf .C1 (uniformLeaf base i label root) := ⟨rfl,List.length_replicate ..⟩

theorem uniform_leaf_address (base : Leaf) (i : Nat) (label root : State) :
    (uniformLeaf base i label root).address = uniformAddress base := rfl

theorem uniform_eval (base : Leaf) (K : Bytes → State) (n : Nat) :
    eval K (uniformProgram base n) = (uniformLog base K n,uniformValue base K n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [uniformProgram,eval_bind,ih,eval,uniformLog,uniformValue,List.append_assoc]

theorem uniform_log_length (base : Leaf) (K : Bytes → State) (n : Nat) :
    (uniformLog base K n).length = cellCount n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [uniformLog,List.length_append,List.length_singleton,ih,cellCount]

theorem uniform_events_length (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : (uniformEvents base K root n i off).length = cellCount n := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih => simp only [uniformEvents,List.length_append,List.length_singleton,ih,cellCount]

theorem uniform_build_root (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : (uniformBuild base K root n i off).root = uniformValue base K n := by
  cases n <;> rfl

theorem uniform_build_event (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) : (uniformBuild base K root n i off).event + 1 = off+cellCount n := by
  cases n <;> simp only [uniformBuild,TreeBuild.event,cellCount] <;> omega

theorem uniform_raw_reads (base : Leaf) (K : Bytes → State) (root : State)
    (n i off : Nat) (x : Public) :
    allReads x ((uniformEvents base K root n i off).flatMap SEvent.erase) = uniformLog base K n := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih =>
    simp only [uniformEvents,List.flatMap_append,allReads,List.flatMap_append] at ih ⊢
    simp only [ih,uniformLog,List.flatMap_cons,List.flatMap_nil,SEvent.erase,
      eventReads,Repaired.frameAddress,uniformValue,List.singleton_append]

theorem uniform_log_consistent (base : Leaf) (K : Bytes → State) (n : Nat) :
    ∀ av ∈ uniformLog base K n, av.2 = K av.1 := by
  rw [← uniform_eval base K n]
  exact FS.eval_consistent K (uniformProgram base n)

#print axioms uniform_leaf_source
#print axioms uniform_leaf_address
#print axioms uniform_eval
#print axioms uniform_log_length
#print axioms uniform_events_length
#print axioms uniform_build_root
#print axioms uniform_build_event
#print axioms uniform_raw_reads
#print axioms uniform_log_consistent
end AspisRR.Round89
end
