import AspisMerkleModelLevelPrefix

/-! Existing-model traversal on the full slot and counted prefix has identical
recomputed nodes. No source behaviour or successful run is assumed. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

def levelsOutput (H : Oracle) (height : Nat) (live : Live) (nodes : Bytes) : Option Live :=
  ((eval H (runLevels height live nodes)).2).map Prod.fst

theorem levelsOutput_step (H : Oracle) (height : Nat) (live : Live) (nodes : Bytes) :
    levelsOutput H (height+1) live nodes =
      match (eval H (runLevel live.length live nodes)).2 with
      | none => none
      | some (next,remaining) => levelsOutput H height next remaining := by
  simp only [levelsOutput, runLevels, eval_bind]
  cases first : (eval H (runLevel live.length live nodes)).2 with
  | none => simp [first, eval]
  | some result => rcases result with ⟨next,remaining⟩; simp [first]

theorem levelsOutput_take (height : Nat) (H : Oracle) (live : Live) (nodes : Bytes) :
    levelsOutput H height live (nodes.take (32 * nodeCount height (live.map Prod.fst))) =
      levelsOutput H height live nodes := by
  induction height generalizing live nodes with
  | zero => simp [levelsOutput, runLevels, nodeCount, eval]
  | succ height ih =>
    let firstCost := levelBytes live.length live
    let totalCost := 32 * nodeCount (height+1) (live.map Prod.fst)
    have costBound : firstCost ≤ totalCost := by
      simp only [firstCost, totalCost, levelBytes, nodeCount, Nat.mul_add, List.length_map]
      omega
    have firstEqual : levelOutput H live.length live (nodes.take totalCost) =
        levelOutput H live.length live nodes := by
      calc
        levelOutput H live.length live (nodes.take totalCost) =
            levelOutput H live.length live ((nodes.take totalCost).take firstCost) :=
          (levelOutput_take live.length H live (nodes.take totalCost)).symm
        _ = levelOutput H live.length live (nodes.take firstCost) := by
          rw [List.take_take, Nat.min_eq_left costBound]
        _ = levelOutput H live.length live nodes := levelOutput_take live.length H live nodes
    change levelsOutput H (height+1) live (nodes.take totalCost) = _
    rw [levelsOutput_step, levelsOutput_step]
    cases first : (eval H (runLevel live.length live nodes)).2 with
    | none =>
      cases truncated : (eval H (runLevel live.length live (nodes.take totalCost))).2 with
      | none => simp [first,truncated]
      | some result => simp [levelOutput,first,truncated] at firstEqual
    | some result =>
      rcases result with ⟨next,remaining⟩
      cases truncated : (eval H (runLevel live.length live (nodes.take totalCost))).2 with
      | none => simp [levelOutput,first,truncated] at firstEqual
      | some result =>
        rcases result with ⟨next',remaining'⟩
        have sameNext : next' = next := by simpa [levelOutput,first,truncated] using firstEqual
        subst next'
        have fullCount := runLevel_count live.length H live nodes next remaining first
        have prefixCount := runLevel_count live.length H live (nodes.take totalCost) next remaining' truncated
        have costEq : totalCost = firstCost + 32 * nodeCount height (next.map Prod.fst) := by
          simp only [totalCost, firstCost, levelBytes, nodeCount, Nat.mul_add, List.length_map]
          rw [fullCount.1]
        have remEq : remaining' = remaining.take (32 * nodeCount height (next.map Prod.fst)) := by
          rw [prefixCount.2, fullCount.2]
          change (nodes.take totalCost).drop firstCost =
            (nodes.drop firstCost).take (32 * nodeCount height (next.map Prod.fst))
          rw [List.drop_take, costEq]
          simp
        simp only [first,truncated]
        rw [remEq]
        exact ih next remaining

theorem runLevels_take_success (height : Nat) (H : Oracle) (live : Live) (nodes : Bytes)
    (out : Live) (remaining : Bytes)
    (success : (eval H (runLevels height live nodes)).2 = some (out,remaining)) :
    (eval H (runLevels height live
      (nodes.take (32 * nodeCount height (live.map Prod.fst))))).2 = some (out,[]) := by
  have sameOutput := levelsOutput_take height H live nodes
  rw [levelsOutput, levelsOutput, success] at sameOutput
  cases truncated : (eval H (runLevels height live
      (nodes.take (32 * nodeCount height (live.map Prod.fst))))).2 with
  | none => simp [truncated] at sameOutput
  | some result =>
    rcases result with ⟨next,rem⟩
    have sameNext : next = out := by simpa [truncated] using sameOutput
    subst next
    have count := runLevels_count height H live
      (nodes.take (32 * nodeCount height (live.map Prod.fst))) out rem truncated
    have empty : rem = [] := by simpa [List.drop_take] using count
    simpa only [empty] using truncated

#print axioms levelsOutput_step
#print axioms levelsOutput_take
#print axioms runLevels_take_success
end AspisRefine.Merkle
end
