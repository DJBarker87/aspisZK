import CausalTranscript5

set_option autoImplicit false
noncomputable section
namespace PVSim.Causal
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR (Public)
open AspisRR.Repaired
open PVSim.Round23 PVSim.Round23.Provenance
open PVSim.Prelude PVSim.PreludeJoin

/-- Generic builder domain substitution, with 0x12 binary parents unchanged. -/
def foldedAddress6 : Bytes → Bytes
  | a::rest => if a = 0x10 then
      match rest with
      | b::tail => if b = 0x71 then 0x10::0x72::tail else a::rest
      | [] => [a]
    else a::rest
  | [] => []

def foldedHash6 (H : Hash) : Hash := fun a => H (foldedAddress6 a)
def foldedId6 (d : PModel.Input) : CommitmentId := ⟨d.attempt,2⟩
def foldedLeaf6 (l : Leaf) : Leaf := {l with instanceId := ⟨l.instanceId.attempt,2⟩,tag := 0x72}
def foldedEvent6 : SEvent → SEvent
  | .commit _ l v p c o => .commit .folded (foldedLeaf6 l) v p c o
  | .buildNode id _ l i le re a b v p c o =>
      .buildNode ⟨id.attempt,2⟩ .folded l i le re a b v p c o
  | .treeBuilt id _ h j r => .treeBuilt ⟨id.attempt,2⟩ .folded h j r
  | e => e

def foldedRoot6 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) : State :=
  PModel.foldRow x (foldedHash6 H) d h 0

def foldedEvents6 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) : List SEvent :=
  (bodyEvents3 x (foldedHash6 H) d h).map foldedEvent6

def foldedTreeCode6 (x : Public) (d : PModel.Input) (h : Nat) :
    Program Bytes State (State × List SEvent) :=
  bind (readdress3 foldedAddress6 (treeBodyCode3 x d h)) fun r =>
    .done (r.1,r.2.map foldedEvent6)

theorem folded_reads6 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    (sreads x (bodyEvents3 x (foldedHash6 H) d h)).map (fun q => (foldedAddress6 q.1,q.2)) =
      sreads x (foldedEvents6 x H d h) := by
  simp only [foldedEvents6,bodyEvents3,PModel.closed,List.map_append,sreads_append,
    List.map_cons,List.map_nil]
  simp [sreads,List.flatMap_map,List.flatMap_append,PModel.leafEvent,PModel.leaf,
    List.map_flatMap,List.flatMap_assoc,Function.comp_def,PModel.nodeEvent,foldedEvent6,foldedLeaf6,
    SEvent.erase,PVSim.Round23.eventReads,frameAddress,foldedAddress6,
    AspisRR.Fixed.saltedLeafAddress,AspisR1.BinMerkle32Leaf.leafInput,
    AspisRR.Fixed.nodeAddress,flatMap_one,List.map_map]

theorem foldedTreeCode6_eval (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    eval H (foldedTreeCode6 x d h) =
      (sreads x (foldedEvents6 x H d h),(foldedRoot6 x H d h,foldedEvents6 x H d h)) := by
  simp only [foldedTreeCode6,eval_bind,readdress3_eval]
  rw [treeCode_eval3]
  simp only [eval]
  change ((sreads x (bodyEvents3 x (foldedHash6 H) d h)).map
    (fun q => (foldedAddress6 q.1,q.2)) ++ [],
    PModel.foldRow x (foldedHash6 H) d h 0,
    (bodyEvents3 x (foldedHash6 H) d h).map foldedEvent6) = _
  rw [folded_reads6]
  simp [foldedRoot6,foldedEvents6]

theorem folded_built_root6 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    foldedRoot6 x H d h ∈ PModel.builtRoots (foldedEvents6 x H d h) := by
  simp [foldedEvents6,bodyEvents3,List.map_append,foldedEvent6,PModel.builtRoots,
    List.filterMap_append,foldedRoot6]

theorem three_ids6 (attempt : Nat) :
    (⟨attempt,0⟩ : CommitmentId) ≠ ⟨attempt,1⟩ ∧
    (⟨attempt,0⟩ : CommitmentId) ≠ ⟨attempt,2⟩ ∧
    (⟨attempt,1⟩ : CommitmentId) ≠ ⟨attempt,2⟩ := by
  simp

theorem body_reads_length6 (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    (sreads x (bodyEvents3 x H d h)).length = PModel.offset h (h+1) := by
  have hc := c1_closed_count3 x H d h 0
  simp only [Semantic.readCount,List.flatMap_map,Function.comp_def,
    PreludeJoin.eventReads,relocate_erases] at hc
  simpa [bodyEvents3,sreads,List.flatMap_append,SEvent.erase] using hc

theorem foldedTreeCode6_slots (x : Public) (H : Hash) (d : PModel.Input) (h : Nat) :
    (eval H (foldedTreeCode6 x d h)).1.length = PModel.offset h (h+1) := by
  simp only [foldedTreeCode6,eval_bind,readdress3_eval,treeCode_eval3,eval,
    List.append_nil,List.length_map]
  exact body_reads_length6 x (foldedHash6 H) d h

#print axioms foldedTreeCode6_eval
#print axioms folded_built_root6
#print axioms three_ids6
#print axioms foldedTreeCode6_slots
end PVSim.Causal
end
