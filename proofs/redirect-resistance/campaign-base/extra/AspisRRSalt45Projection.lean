import AspisRRSalt44Projection

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt45
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt34 AspisRR.RoundSalt35 AspisRR.RoundSalt44
open AspisRR.Round89 (cellCount)

/-- Every event projects at the consumer's fixed node domain. -/
theorem default_tree_projectable (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    ∀ e ∈ treeEvents 0x12 family id leaf K n i off,
      ∃ old, e.toDefault = some old := by
  induction n generalizing i off with
  | zero =>
    simp only [treeEvents, List.mem_singleton]
    intro e h
    subst e
    exact ⟨_, rfl⟩
  | succ n ih =>
    simp only [treeEvents, List.mem_append, List.mem_singleton]
    intro e h
    rcases h with (h | h) | h
    · exact ih _ _ e h
    · exact ih _ _ e h
    · subst e
      exact ⟨_, rfl⟩

/-- A non-default node domain cannot project, even at height one. -/
theorem nondefault_tree_not_projectable (tag : Fin 256) (family : Tree)
    (id : CommitmentId) (leaf : Nat → Leaf) (K : Bytes → State) (i off : Nat)
    (different : tag ≠ 0x12) :
    ¬ (∀ e ∈ treeEvents tag family id leaf K 1 i off,
      ∃ old, e.toDefault = some old) := by
  intro h
  have mem : TreeEvent.node tag id family 0 i (off+cellCount 0-1)
      (off+cellCount 0+cellCount 0-1) (treeValue tag leaf K 0 (2*i))
      (treeValue tag leaf K 0 (2*i+1)) (treeValue tag leaf K 1 i)
      false false (treeValue tag leaf K 1 i, []) ∈
      treeEvents tag family id leaf K 1 i off := by
    simp [treeEvents]
  obtain ⟨old, he⟩ := h _ mem
  simp [TreeEvent.toDefault, different] at he

#print axioms default_tree_projectable
#print axioms nondefault_tree_not_projectable
end AspisRR.RoundSalt45
end
