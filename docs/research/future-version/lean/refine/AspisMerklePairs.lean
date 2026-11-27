import AspisMerkleLevelBoundary
import AspisMerkleLevelOrder
import AspisMerkleLeafBoundary

/-! Symbolic equations for the source's two-level ping-pong loop. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps

abbrev PairResult := Indices × Digests × Usize × Usize × Bool

theorem pairs_loop_unfold (H : Oracle) (idx : Indices) (val other : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (short : Bool) (pair : I32) :
    aspis_r1_cost_probe.multiproof.verify_counting_merged_loop
      (dig H) () idx val n slot other at_ short pair = (do
        let flow ← aspis_r1_cost_probe.multiproof.verify_counting_merged_loop.body
          (dig H) () slot idx val n other at_ short pair
        match flow with
        | .done r => .ok r
        | .cont (is,vs,width,scratch,cursor,short',pair') =>
          aspis_r1_cost_probe.multiproof.verify_counting_merged_loop
            (dig H) () is vs width slot scratch cursor short' pair') := by
  unfold aspis_r1_cost_probe.multiproof.verify_counting_merged_loop
  rw [loop]
  apply congrArg (fun k => Std.bind
    (aspis_r1_cost_probe.multiproof.verify_counting_merged_loop.body
      (dig H) () slot idx val n other at_ short pair) k)
  funext flow
  cases flow with
  | done r => rfl
  | cont state => rcases state with ⟨is,vs,width,scratch,cursor,short',pair'⟩; rfl

theorem pairs_loop_short (H : Oracle) (idx : Indices) (val other : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (pair : I32) :
    aspis_r1_cost_probe.multiproof.verify_counting_merged_loop
      (dig H) () idx val n slot other at_ true pair = .ok (idx,val,n,at_,true) := by
  rw [pairs_loop_unfold]
  simp [aspis_r1_cost_probe.multiproof.verify_counting_merged_loop.body,
    Bind.bind, bind_ok]

theorem pairs_loop_finish (H : Oracle) (idx : Indices) (val other : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (short : Bool) (pair : I32)
    (finished : 9 ≤ pair.val) :
    aspis_r1_cost_probe.multiproof.verify_counting_merged_loop
      (dig H) () idx val n slot other at_ short pair = .ok (idx,val,n,at_,short) := by
  rw [pairs_loop_unfold]
  simp [aspis_r1_cost_probe.multiproof.verify_counting_merged_loop.body,
    IScalar.lt_equiv, show ¬ pair.val < 9 by omega, Bind.bind, bind_ok]

theorem pair_increment (pair : I32) (lower : 0 ≤ pair.val) (upper : pair.val < 9) :
    (I32.wrapping_add pair 1#i32).val = pair.val+1 := by
  rw [I32.wrapping_add_val_eq]
  change Int.bmod (pair.val+1) (2^32) = _
  apply Int.bmod_eq_of_le <;> omega

theorem runLevels_two (H : Oracle) (height : Nat) (live : Live) (nodes : Bytes) :
    (eval H (runLevels (height+2) live nodes)).2 =
      match (eval H (runLevel live.length live nodes)).2 with
      | none => none
      | some (next,remaining) =>
        match (eval H (runLevel next.length next remaining)).2 with
        | none => none
        | some (next',remaining') => (eval H (runLevels height next' remaining')).2 := by
  simp only [runLevels, eval_bind]
  cases first : (eval H (runLevel live.length live nodes)).2 with
  | none => simp [first, eval]
  | some result =>
    rcases result with ⟨next,remaining⟩
    simp only [first]
    cases second : (eval H (runLevel next.length next remaining)).2 with
    | none => simp [second, eval_bind, eval]
    | some result => rcases result with ⟨next',remaining'⟩; simp [second, eval_bind, eval]

#print axioms pairs_loop_unfold
#print axioms pairs_loop_short
#print axioms pairs_loop_finish
#print axioms pair_increment
#print axioms runLevels_two
end AspisRefine.Merkle
end
