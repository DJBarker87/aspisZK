import AspisMerkleLeafPrefix
import AspisMerkleNodes
import AspisMerkleSiblingRead

/-! Symbolic equations for the pinned merged-level loop. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP
open AspisR1.OraclePortFrozenOrder
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

abbrev LevelState := Indices × Digests × Usize × Usize × Usize × U32
abbrev LevelResult := Option (Usize × Usize) × Indices × Digests
abbrev LevelFlow := ControlFlow LevelState LevelResult

theorem bytesOf_stateOf (v : DigestBytes) : bytesOf (stateOf v) = v := by
  apply stateOf_injective
  rw [stateOf_bytesOf]

theorem parent_refines_bytes (H : Oracle) (left right old : DigestBytes) :
    (dig H).digest_into () (parentParts left right) old =
      .ok (bytesOf (H (AspisR1.BinMerkle32Path.nodeInput
        (AspisR1.OracleDecisionMultiTree.children (stateOf left) (stateOf right))))) := by
  simpa only [bytesOf_stateOf] using parent_refines H (stateOf left) (stateOf right) old

#print axioms parent_refines_bytes

theorem level_loop_unfold (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (tag sep : Array U8 1#usize)
    (w i : Usize) (index : U32) :
    aspis_r1_cost_probe.multiproof.merged_level_loop
      (dig H) () idx cur nxt n slot at_ tag sep w i index = (do
        let flow ← aspis_r1_cost_probe.multiproof.merged_level_loop.body
          (dig H) () cur n slot tag sep idx nxt at_ w i index
        match flow with
        | .done r => .ok r
        | .cont (is, vs, a, width, cursor, carried) =>
          aspis_r1_cost_probe.multiproof.merged_level_loop
            (dig H) () is cur vs n slot a tag sep width cursor carried) := by
  unfold aspis_r1_cost_probe.multiproof.merged_level_loop
  rw [loop]
  apply congrArg (fun k => Std.bind
    (aspis_r1_cost_probe.multiproof.merged_level_loop.body
      (dig H) () cur n slot tag sep idx nxt at_ w i index) k)
  funext flow
  cases flow with
  | done r => rfl
  | cont s => rcases s with ⟨is, vs, a, width, cursor, carried⟩; rfl

theorem level_body_finish (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (tag sep : Array U8 1#usize)
    (w i : Usize) (index : U32) (finished : n.val ≤ i.val) :
    aspis_r1_cost_probe.multiproof.merged_level_loop.body
      (dig H) () cur n slot tag sep idx nxt at_ w i index =
      .ok (.done (some (w, at_), idx, nxt)) := by
  simp [aspis_r1_cost_probe.multiproof.merged_level_loop.body,
    UScalar.lt_equiv, show ¬ i.val < n.val by omega]

theorem level_loop_finish (H : Oracle) (idx : Indices) (cur nxt : Digests)
    (n : Usize) (slot : Slice U8) (at_ : Usize) (tag sep : Array U8 1#usize)
    (w i : Usize) (index : U32) (finished : n.val ≤ i.val) :
    aspis_r1_cost_probe.multiproof.merged_level_loop
      (dig H) () idx cur nxt n slot at_ tag sep w i index =
      .ok (some (w, at_), idx, nxt) := by
  rw [level_loop_unfold, level_body_finish H idx cur nxt n slot at_ tag sep w i index finished]
  simp only [Bind.bind, bind_ok]

/-- All writes to the live parent prefix increment width without wrapping. -/
theorem level_width_no_wrap (w : Usize) (bound : w.val < 22) :
    (Usize.wrapping_add w 1#usize).val = w.val+1 := by
  rw [Usize.wrapping_add_val_eq]
  change (w.val+1) % UScalar.size .Usize = _
  apply Nat.mod_eq_of_lt
  have hs : 22 < UScalar.size .Usize := (22#usize).hSize
  omega

#print axioms bytesOf_stateOf
#print axioms level_loop_unfold
#print axioms level_body_finish
#print axioms level_loop_finish
#print axioms level_width_no_wrap
end AspisRefine.Merkle
end
