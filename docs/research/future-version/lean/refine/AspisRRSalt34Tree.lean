import AspisRRSalt33Route

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt34
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.VisitTrace Round50 Round84 Round163Core RoundSalt9
open Round89 (cellCount)

def value (τ : Fin 256) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) : Nat → Nat → State
  | 0, i => K (indexedAddress σ base i)
  | n+1, i => K (nodeAddrT τ (value τ σ base K n (2*i)) (value τ σ base K n (2*i+1)))

def program (τ : Fin 256) (σ : Leaf → Nat → State) (base : Leaf) : Nat → Nat → Program Bytes State State
  | 0, i => .ask (indexedAddress σ base i) fun v => .done v
  | n+1, i => bind (program τ σ base n (2*i)) fun a =>
      bind (program τ σ base n (2*i+1)) fun b => .ask (nodeAddrT τ a b) fun v => .done v

def build (τ : Fin 256) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) :
    (n : Nat) → Nat → Nat → TreeBuild n
  | 0, i, off => .leaf off (indexedLeaf σ base i (value τ σ base K 0 i) root)
  | n+1, i, off => .node (off+cellCount n+cellCount n)
      (build τ σ base K root n (2*i) off)
      (build τ σ base K root n (2*i+1) (off+cellCount n)) (value τ σ base K (n+1) i)

def events (τ : Fin 256) (family : Tree) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) :
    Nat → Nat → Nat → List SEvent
  | 0, i, _ => [.commit family (indexedLeaf σ base i (value τ σ base K 0 i) root)
      (value τ σ base K 0 i) false false (value τ σ base K 0 i,[])]
  | n+1, i, off => events τ family σ base K root n (2*i) off ++
      events τ family σ base K root n (2*i+1) (off+cellCount n) ++
      [.buildNode base.instanceId family n i
        (build τ σ base K root n (2*i) off).event
        (build τ σ base K root n (2*i+1) (off+cellCount n)).event
        (value τ σ base K n (2*i)) (value τ σ base K n (2*i+1)) (value τ σ base K (n+1) i)
        false false (value τ σ base K (n+1) i,[])]

def run (τ : Fin 256) (family marker : Tree) (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) : SRun :=
  ⟨[], events τ family σ base K (value τ σ base K n 0) n 0 0 ++
    [.treeBuilt base.instanceId marker n (build τ σ base K (value τ σ base K n 0) n 0 0).event (value τ σ base K n 0)], none⟩

theorem value_default (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n i : Nat) :
    value 0x12 σ base K n i = indexedValue σ base K n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [value, indexedValue, ih, nodeAddrT_default]

theorem program_default (σ : Leaf → Nat → State) (base : Leaf) (n i : Nat) :
    program 0x12 σ base n i = indexedProgram σ base n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [program, indexedProgram, ih, nodeAddrT_default]

theorem build_default (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    build 0x12 σ base K root n i off = indexedBuild σ base K root n i off := by
  induction n generalizing i off with
  | zero => simp only [build, indexedBuild, value_default]
  | succ n ih => simp only [build, indexedBuild, ih, value_default]

theorem events_default (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (root : State) (n i off : Nat) :
    events 0x12 .C1 σ base K root n i off = indexedEvents σ base K root n i off := by
  induction n generalizing i off with
  | zero => simp only [events, indexedEvents, value_default]
  | succ n ih => simp only [events, indexedEvents, ih, value_default, build_default]

theorem run_default (σ : Leaf → Nat → State) (base : Leaf) (K : Bytes → State) (n : Nat) :
    run 0x12 .C1 .C1 σ base K n = indexedRun σ base K n := by
  simp only [run, indexedRun, value_default, events_default, build_default]

/-- Existing structured node events always erase to the fixed node address. -/
theorem node_event_address_fixed (x : Public) (id : CommitmentId) (family : Tree)
    (level index le re : Nat) (l r v : State) (p c : Bool) (o : State × List Bytes) :
    allReads x (SEvent.erase (.buildNode id family level index le re l r v p c o)) =
      [(Fixed.nodeAddress l r, v)] := rfl

/-- A nondefault tagged node query cannot be the query erased from any structured node event. -/
theorem tagged_node_event_mismatch (τ : Fin 256) (h : τ ≠ 0x12) (l r l' r' : State) :
    nodeAddrT τ l r ≠ Fixed.nodeAddress l' r' :=
  RoundSalt33.node_nondefault τ l r l' r' h

#print axioms value_default
#print axioms program_default
#print axioms build_default
#print axioms events_default
#print axioms run_default
#print axioms node_event_address_fixed
#print axioms tagged_node_event_mismatch
end AspisRR.RoundSalt34
end
