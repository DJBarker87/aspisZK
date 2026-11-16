import AspisMerkleModelLevelsPrefix
import AspisMerkleCountedRefine

/-! The existing verifyInPlaceB root test on its counted byte prefix. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw
attribute [local instance] Classical.propDecidable

theorem verifyInPlace_prefix_model (H : Oracle) (root : State) (live : Live) (nodes : Bytes) :
    (eval H (AspisOneTx.verifyInPlaceB 22 root live
      (nodes.take (32 * nodeCount 18 (live.map Prod.fst))))).2 =
      if AspisOneTx.wellFormedB 22 (live.map Prod.fst) then
        match (eval H (runLevels 18 live nodes)).2 with
        | none => false
        | some (out,_) => rootMatches root out
      else false := by
  by_cases good : AspisOneTx.wellFormedB 22 (live.map Prod.fst)
  · simp only [if_pos good]
    cases outcome : (eval H (runLevels 18 live nodes)).2 with
    | none =>
      have projection := levelsOutput_take 18 H live nodes
      have prefNone : (eval H (runLevels 18 live
          (nodes.take (32 * nodeCount 18 (live.map Prod.fst))))).2 = none := by
        cases pref : (eval H (runLevels 18 live
            (nodes.take (32 * nodeCount 18 (live.map Prod.fst))))).2 with
        | none => rfl
        | some result => simp [levelsOutput, pref, outcome] at projection
      unfold AspisOneTx.verifyInPlaceB
      split
      · simp [AspisV8R19.OracleProgramOps.eval_bind, prefNone, eval]
      · simp [eval]
    | some result =>
      rcases result with ⟨out,remaining⟩
      simp only [outcome]
      have prefixSuccess := runLevels_take_success 18 H live nodes out remaining outcome
      have available := runLevels_available 18 H live nodes out remaining outcome
      have length : (nodes.take (32 * nodeCount 18 (live.map Prod.fst))).length =
          32 * nodeCount 18 (live.map Prod.fst) := by
        simp only [List.length_take, Nat.min_eq_left available]
      unfold AspisOneTx.verifyInPlaceB
      rw [if_pos (show AspisOneTx.wellFormedB 22 (live.map Prod.fst) ∧
          (nodes.take (32 * nodeCount 18 (live.map Prod.fst))).length % 32 = 0 from
          ⟨good, by rw [length]; omega⟩)]
      simp only [AspisV8R19.OracleProgramOps.eval_bind, prefixSuccess, eval]
      cases out with
      | nil => simp [rootMatches]
      | cons head rest =>
        rcases head with ⟨i,d⟩
        cases rest with
        | nil => simp [rootMatches]
        | cons head rest => simp [rootMatches]
  · simp [AspisOneTx.verifyInPlaceB, good, eval]

#print axioms verifyInPlace_prefix_model
end AspisRefine.Merkle
end
