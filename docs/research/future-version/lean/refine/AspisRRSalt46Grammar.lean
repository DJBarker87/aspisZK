import AspisRRSalt45Reads

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt46
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt9 AspisRR.RoundSalt34 AspisRR.RoundSalt35
open AspisRR.Round89 (cellCount)

abbrev NodeAddress := State → State → Bytes

def nodeC (l r : State) : Bytes := [0x12] ++ bytes l ++ [0xFF] ++ bytes r

def value (node : NodeAddress) (leaf : Nat → Leaf) (K : Bytes → State) : Nat → Nat → State
  | 0, i => K (leaf i).address
  | n+1, i => K (node (value node leaf K n (2*i)) (value node leaf K n (2*i+1)))

def program (node : NodeAddress) (addr : Nat → Bytes) : Nat → Nat → Program Bytes State State
  | 0, i => .ask (addr i) fun v => .done v
  | n+1, i => bind (program node addr n (2*i)) fun a =>
      bind (program node addr n (2*i+1)) fun b => .ask (node a b) fun v => .done v

def events (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) : Nat → Nat → Nat → List SEvent
  | 0, i, _ => [.commit family (leaf i) (value node leaf K 0 i) false false (value node leaf K 0 i, [])]
  | n+1, i, off => events node family id leaf K n (2*i) off ++
      events node family id leaf K n (2*i+1) (off+cellCount n) ++
      [.buildNode id family n i (off+cellCount n-1) (off+cellCount n+cellCount n-1)
        (value node leaf K n (2*i)) (value node leaf K n (2*i+1))
        (value node leaf K (n+1) i) false false (value node leaf K (n+1) i, [])]

/-- The node-address parameter affects reads of structured node events. -/
def eventReads (node : NodeAddress) (x : Public) : SEvent → List (Bytes × State)
  | .buildNode _ _ _ _ _ _ l r v _ _ _ => [(node l r,v)]
  | e => allReads x e.erase

theorem old_value (tag : Fin 256) (leaf : Nat → Leaf) (K : Bytes → State) (n i : Nat) :
    value (nodeAddrT tag) leaf K n i = treeValue tag leaf K n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [value, treeValue, ih]

theorem old_program (tag : Fin 256) (addr : Nat → Bytes) (n i : Nat) :
    program (nodeAddrT tag) addr n i = stageProgram tag addr n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [program, stageProgram, ih]

theorem old_eventReads (x : Public) (e : SEvent) :
    eventReads Fixed.nodeAddress x e = allReads x e.erase := by
  cases e <;> rfl

theorem replay (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) (x : Public) :
    eval K (program node (fun j => (leaf j).address) n i) =
      ((events node family id leaf K n i off).flatMap (eventReads node x), value node leaf K n i) := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih =>
    simp only [program, eval_bind, ih (2*i) off, ih (2*i+1) (off+cellCount n), eval,
      events, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, eventReads, value,
      List.nil_append, List.append_nil, List.append_assoc]

#print axioms old_value
#print axioms old_program
#print axioms old_eventReads
#print axioms replay
end AspisRR.RoundSalt46
end
