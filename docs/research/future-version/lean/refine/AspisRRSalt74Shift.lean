import AspisRRSalt74Identification
import AspisRRSalt53Induction

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt74
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.Round89 (cellCount)

theorem events_shift (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off base : Nat) :
    (events node family id leaf K n i off).map (shiftEvent base) =
      events node family id leaf K n i (base + off) := by
  induction n generalizing i off with
  | zero => simp [events, shiftEvent]
  | succ n ih =>
    simp only [events, List.map_append, List.map_cons, List.map_nil, ih, shiftEvent]
    have pos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
    simp only [Nat.add_assoc]
    congr 3 <;> omega

theorem completed_shift (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n base : Nat) :
    (completed node family id leaf K n).map (shiftEvent base) =
      events node family id leaf K n 0 base ++
      [.treeBuilt id family n (base + (cellCount n - 1)) (value node leaf K n 0)] := by
  simp only [completed, List.map_append, List.map_cons, List.map_nil, events_shift,
    Nat.add_zero, shiftEvent]

/-- An offset stage embedded in a larger run has a valid absolute-index tree. -/
theorem embedded_shifted_valid (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (root : State) (leaf : Nat → Leaf) (K : Bytes → State) (x : Public)
    (h : History) (r : SRun)
    (metadata : ∀ i, (leaf i).instanceId = id ∧ (leaf i).root = root ∧
      (leaf i).position = i ∧ (leaf i).label = K (leaf i).address)
    (recvd : ∀ j a, receivedAt node x h r j a (K a) = K a)
    (n : Nat) (before after : List SEvent)
    (shape : r.events = before ++ (completed node family id leaf K n).map
      (shiftEvent before.length) ++ after) :
    valid node x h r id family root 0 (RoundSalt47.build node leaf K n 0 before.length) := by
  apply RoundSalt53.embedded_valid node family id root leaf K x h r metadata recvd n 0 before
    ([.treeBuilt id family n (before.length + (cellCount n - 1)) (value node leaf K n 0)] ++ after)
  rw [shape, completed_shift]
  simp only [List.append_assoc]

#print axioms embedded_shifted_valid
#print axioms events_shift
#print axioms completed_shift
end AspisRR.RoundSalt74
end
