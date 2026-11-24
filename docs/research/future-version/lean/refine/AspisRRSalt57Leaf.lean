import AspisRRSalt56StageMarker

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt57
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46 AspisRR.RoundSalt49
open AspisRR.Round89 (cellCount)

/-- Every commit in a generated subtree occurs in its indexed leaves. -/
theorem commit_in_build (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off j : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : (events node family id leaf K n i off)[j]? = some (.commit t l v p c o)) :
    (off+j,l) ∈ (RoundSalt47.build node leaf K n i off).leaves := by
  induction n generalizing i off j with
  | zero =>
    cases j with
    | zero =>
      simp only [events, List.getElem?_cons_zero, Option.some.injEq, SEvent.commit.injEq] at hit
      simp only [RoundSalt47.build, Round50.TreeBuild.leaves, List.mem_singleton, Nat.add_zero]
      exact congrArg (fun z => (off,z)) hit.2.1.symm
    | succ j => simp [events] at hit
  | succ n ih =>
    simp only [events, List.getElem?_append, List.length_append, events_length] at hit
    by_cases big : j < cellCount n + cellCount n
    · simp only [big, ↓reduceIte] at hit
      by_cases h : j < cellCount n
      · simp only [h, ↓reduceIte] at hit
        simp only [RoundSalt47.build, Round50.TreeBuild.leaves, List.mem_append]
        exact Or.inl (ih (2*i) off j hit)
      · simp only [h, ↓reduceIte] at hit
        simp only [RoundSalt47.build, Round50.TreeBuild.leaves, List.mem_append]
        right
        have heq : off + cellCount n + (j - cellCount n) = off+j := by omega
        simpa only [heq] using ih (2*i+1) (off+cellCount n) (j-cellCount n) hit
    · simp only [big, ↓reduceIte] at hit
      cases hj : j - (cellCount n + cellCount n) with
      | zero => simp [hj] at hit
      | succ q => simp [hj] at hit

#print axioms commit_in_build
end AspisRR.RoundSalt57
end
