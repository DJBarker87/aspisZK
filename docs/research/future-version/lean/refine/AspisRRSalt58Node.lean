import AspisRRSalt57StageLeaf

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt58
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46 AspisRR.RoundSalt49 AspisRR.Round50
open AspisRR.Round89 (cellCount)

/-- Each generated internal-node event has an indexed receipt. -/
theorem node_in_build (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State)
    (labels : ∀ i, (leaf i).label = K (leaf i).address)
    (n i off j : Nat) (id' : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right answer : State) (p c : Bool) (o : State × List Bytes)
    (hit : (events node family id leaf K n i off)[j]? =
      some (.buildNode id' t level index le re left right answer p c o)) :
    NodeReceipt.mk 0 (off+j) id' t level index left right ∈
      (RoundSalt47.build node leaf K n i off).nodes 0 id family i := by
  induction n generalizing i off j with
  | zero => cases j <;> simp [events] at hit
  | succ n ih =>
    simp only [events, List.getElem?_append, List.length_append, events_length] at hit
    by_cases big : j < cellCount n + cellCount n
    · simp only [big, ↓reduceIte] at hit
      by_cases h : j < cellCount n
      · simp only [h, ↓reduceIte] at hit
        simp only [RoundSalt47.build, TreeBuild.nodes, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl (ih (2*i) off j hit))
      · simp only [h, ↓reduceIte] at hit
        simp only [RoundSalt47.build, TreeBuild.nodes, List.mem_cons, List.mem_append]
        right; right
        have heq : off + cellCount n + (j - cellCount n) = off+j := by omega
        simpa only [heq] using ih (2*i+1) (off+cellCount n) (j-cellCount n) hit
    · simp only [big, ↓reduceIte] at hit
      cases hj : j - (cellCount n + cellCount n) with
      | zero =>
        simp only [hj, List.getElem?_cons_zero, Option.some.injEq, SEvent.buildNode.injEq] at hit
        obtain ⟨rfl, rfl, rfl, rfl, _, _, rfl, rfl, _, _, _, _⟩ := hit
        simp only [RoundSalt47.build, TreeBuild.nodes, List.mem_cons]
        left
        have hj' : j = cellCount n + cellCount n := by omega
        simp only [hj', RoundSalt47.build_root node leaf K labels, Nat.add_assoc]
      | succ q => simp [hj] at hit

#print axioms node_in_build
end AspisRR.RoundSalt58
end
