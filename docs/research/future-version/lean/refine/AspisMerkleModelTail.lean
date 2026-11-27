import AspisMerkleModelInPlacePrefix

/-! A value equation for the unchanged model tailB on a complete slot. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open AspisR1.OraclePortCompactDraft AspisR1.OraclePortSelectedDraft
open AspisR1.OraclePortBatchDraft
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable

theorem tailB_full_slot (H : Oracle) (p : Parsed) (kind cap start : Nat)
    (live : Live) (nodes : Bytes)
    (wire : slice p.wire start (32*cap) = nodes) (complete : nodes.length = 32*cap) :
    (eval H (AspisOneTx.tailB 22 cap start p kind live)).2 =
      if AspisOneTx.wellFormedB 22 (live.map Prod.fst) then
        match (eval H (runLevels 18 live nodes)).2 with
        | none => false
        | some (out,_) =>
          if nodes.drop (32*nodeCount 18 (live.map Prod.fst)) =
              List.replicate (32*(cap-nodeCount 18 (live.map Prod.fst))) 0 then
            rootMatches (committedRoot p kind) out
          else false
      else false := by
  by_cases good : AspisOneTx.wellFormedB 22 (live.map Prod.fst)
  · simp only [if_pos good]
    have prefixEq := verifyInPlace_prefix_model H (committedRoot p kind) live nodes
    simp only [if_pos good] at prefixEq
    cases outcome : (eval H (runLevels 18 live nodes)).2 with
    | none =>
      rw [outcome] at prefixEq
      unfold AspisOneTx.tailB
      simp only [if_pos good,wire]
      split
      · exact prefixEq
      · rfl
    | some result =>
      rcases result with ⟨out,remaining⟩
      simp only [outcome]
      rw [outcome] at prefixEq
      have available := runLevels_available 18 H live nodes out remaining outcome
      have countBound : nodeCount 18 (live.map Prod.fst) ≤ cap := by omega
      unfold AspisOneTx.tailB
      simp only [if_pos good,wire,complete,countBound,true_and]
      split
      · exact prefixEq
      · rfl
  · simp [AspisOneTx.tailB,good,eval]

#print axioms tailB_full_slot
end AspisRefine.Merkle
end
