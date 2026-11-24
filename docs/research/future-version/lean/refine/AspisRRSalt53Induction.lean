import AspisRRSalt53Lookup

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt53
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49 AspisRR.RoundSalt50
open AspisRR.Round89 (cellCount)

/-- Structural induction for an indexed subtree embedded in a complete event run. -/
theorem embedded_valid (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (root : State) (leaf : Nat → Leaf) (K : Bytes → State) (x : Public)
    (h : History) (r : SRun)
    (metadata : ∀ i, (leaf i).instanceId = id ∧ (leaf i).root = root ∧
      (leaf i).position = i ∧ (leaf i).label = K (leaf i).address)
    (recvd : ∀ j a, receivedAt node x h r j a (K a) = K a)
    (n : Nat) (i : Nat) (before after : List SEvent)
    (shape : r.events = before ++ events node family id leaf K n i before.length ++ after) :
    valid node x h r id family root i (RoundSalt47.build node leaf K n i before.length) := by
  induction n generalizing i before after with
  | zero =>
    have lookup := embedded_root node family id leaf K 0 i before after
    rw [← shape] at lookup
    have md := metadata i
    simp only [RoundSalt47.build, valid, SRun.eventAt, rootEvent,
      RoundSalt46.value, cellCount, Nat.add_sub_cancel] at lookup ⊢
    exact ⟨md.1, md.2.1, md.2.2.1, _, false, false, _, lookup,
      (recvd _ _).trans md.2.2.2.symm⟩
  | succ n ih =>
    have pos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
    have lookup := embedded_root node family id leaf K (n+1) i before after
    rw [← shape] at lookup
    have leftShape : r.events = before ++ events node family id leaf K n (2*i) before.length ++
        (events node family id leaf K n (2*i+1) (before.length + cellCount n) ++
          [rootEvent node family id leaf K (n+1) i before.length] ++ after) := by
      rw [shape]
      simp only [events, rootEvent, List.append_assoc]
    have rightShape : r.events =
        (before ++ events node family id leaf K n (2*i) before.length) ++
        events node family id leaf K n (2*i+1)
          (before ++ events node family id leaf K n (2*i) before.length).length ++
        ([rootEvent node family id leaf K (n+1) i before.length] ++ after) := by
      rw [shape]
      simp only [List.length_append, events_length, events, rootEvent, List.append_assoc]
    have left := ih (2*i) before _ leftShape
    have right := ih (2*i+1) (before ++ events node family id leaf K n (2*i) before.length) _ rightShape
    simp only [List.length_append, events_length] at right
    have labels : ∀ j, (leaf j).label = K (leaf j).address := fun j => (metadata j).2.2.2
    have e1 := RoundSalt47.build_event node leaf K n (2*i) before.length
    have e2 := RoundSalt47.build_event node leaf K n (2*i+1) (before.length + cellCount n)
    have v1 := RoundSalt47.build_root node leaf K labels n (2*i) before.length
    have v2 := RoundSalt47.build_root node leaf K labels n (2*i+1) (before.length + cellCount n)
    simp only [Round50.TreeBuild.event] at e1 e2
    simp only [Round50.TreeBuild.root] at v1 v2
    simp only [RoundSalt47.build, valid, Round50.TreeBuild.event, Round50.TreeBuild.root]
    rw [e1, e2, v1, v2]
    refine ⟨by omega, by omega, ?_, left, right⟩
    refine ⟨value node leaf K (n+1) i, false, false, (value node leaf K (n+1) i, []), ?_, ?_⟩
    · have idx : before.length + cellCount (n+1) - 1 = before.length + cellCount n + cellCount n := by
        simp only [cellCount]; omega
      rw [idx] at lookup
      simpa only [SRun.eventAt, rootEvent] using lookup
    · exact recvd _ _

#print axioms embedded_valid
end AspisRR.RoundSalt53
end
