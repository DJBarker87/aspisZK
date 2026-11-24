import AspisRRSalt56Marker

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt56
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46 AspisRR.RoundSalt49
open AspisRR.Round89 (cellCount)

/-- The only completion event in a completed block is its final marker. -/
theorem completed_marker_unique (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n done : Nat)
    (id' : CommitmentId) (family' : Tree) (n' event : Nat) (root : State)
    (atEvent : (completed node family id leaf K n)[done]? =
      some (.treeBuilt id' family' n' event root)) :
    done = cellCount n ∧ id' = id ∧ family' = family ∧ n' = n ∧
      event = cellCount n - 1 ∧ root = value node leaf K n 0 := by
  by_cases h : done < cellCount n
  · have m : SEvent.treeBuilt id' family' n' event root ∈ events node family id leaf K n 0 0 := by
      apply List.mem_of_getElem?
      simpa only [completed, List.getElem?_append, events_length, h, ↓reduceIte] using atEvent
    exact False.elim (events_no_marker node family id leaf K n 0 0 id' family' n' event root m)
  · have eq := atEvent
    simp only [completed, List.getElem?_append, events_length, h, ↓reduceIte] at eq
    have d : done = cellCount n := by
      by_contra ne
      have big : 1 ≤ done - cellCount n := by omega
      have none : ([SEvent.treeBuilt id family n (cellCount n - 1) (value node leaf K n 0)])[done - cellCount n]? = none :=
        List.getElem?_eq_none (by simp only [List.length_singleton]; omega)
      rw [none] at eq
      contradiction
    subst done
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, SEvent.treeBuilt.injEq] at eq
    exact ⟨rfl, eq.1.symm, eq.2.1.symm, eq.2.2.1.symm, eq.2.2.2.1.symm, eq.2.2.2.2.symm⟩

#print axioms completed_marker_unique
end AspisRR.RoundSalt56
end
