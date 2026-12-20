import E2EPortHNightQueryFormVerifierB2

/-!
# E2EPortHNightQueryFormVerifierB3 — the four digest-calling loops and the Merkle / final-round parts

Loops (`qf_loop`, `qf_loop_pot` with explicit measures):

* `final_rounds_loop` (Range 0..6, measure `end - start`, 3 calls per iteration) → 21;
* `merged_level_loop` (measure `22 - w`, `w` the output slot; `Array.update idx w` bounds `w < 22`
  on every `cont` step; ≤ 1 call per iteration) → 23;
* `verify_counting_merged_loop` (measure `9 - pair`, ≤ 2 × 23 calls per iteration) → 460;
* `merged_tree_loop` (slice iterator over the 22 keys; 1 call per key step, 460 on the final step;
  potential `remaining + 460`) → 482.

No `sorry`, no `native_decide`, no new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

noncomputable section
namespace AspisE2E.PortH.Night.QueryForm.X1
open Aeneas Aeneas.Std AspisX1 AspisRefine AspisE2E.PortH.Night.QueryForm
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep

/-- Measure of the counting loop: `9 - pair` (the loop runs while `pair < 9`). -/
def μCM (x : Aeneas.Std.Array Std.U32 22#usize ×
    Aeneas.Std.Array (Aeneas.Std.Array Std.U8 32#usize) 22#usize × Std.Usize ×
    Aeneas.Std.Array (Aeneas.Std.Array Std.U8 32#usize) 22#usize × Std.Usize × Bool × Std.I32) :
    Nat := (9 - x.2.2.2.2.2.2.val).toNat

theorem qf_verify_counting_merged_loop (hash : Unit) (idx : Aeneas.Std.Array Std.U32 22#usize)
    (val : Aeneas.Std.Array (Aeneas.Std.Array Std.U8 32#usize) 22#usize) (n : Std.Usize)
    (slot : Slice Std.U8) (other : Aeneas.Std.Array (Aeneas.Std.Array Std.U8 32#usize) 22#usize)
    («at» : Std.Usize) (short : Bool) (pair : Std.I32) :
    QF ((μCM (idx, val, n, other, «at», short, pair) + 1) * 46) (fun O =>
      aspis_r1_cost_probe.multiproof.verify_counting_merged_loop (dig O) hash idx val n slot other
        «at» short pair) := by
  unfold aspis_r1_cost_probe.multiproof.verify_counting_merged_loop
  refine qf_loop _ μCM 46
    ?_ ?_ (idx, val, n, other, «at», short, pair)
  · intro a
    obtain ⟨idx1, val1, n1, other1, at1, short1, pair1⟩ := a
    try dsimp only
    unfold aspis_r1_cost_probe.multiproof.verify_counting_merged_loop.body
    night_qf_walk [qf_merged_level]
  · intro O a a' h
    obtain ⟨idx1, val1, n1, other1, at1, short1, pair1⟩ := a
    try dsimp only at h
    unfold aspis_r1_cost_probe.multiproof.verify_counting_merged_loop.body at h
    night_post_walk h
    night_post_close h
    all_goals (
      have hw := lift_ok _ _ ‹lift (Std.I32.wrapping_add pair1 1#i32) = Result.ok _›
      subst hw
      have hlt' : pair1.val < 9 := by scalar_tac
      unfold μCM
      try dsimp only
      rw [i32_succ _ hlt']
      omega)

theorem qf_verify_counting_merged_loop_init (hash : Unit) (idx : Aeneas.Std.Array Std.U32 22#usize)
    (val : Aeneas.Std.Array (Aeneas.Std.Array Std.U8 32#usize) 22#usize) (n : Std.Usize)
    (slot : Slice Std.U8) (other : Aeneas.Std.Array (Aeneas.Std.Array Std.U8 32#usize) 22#usize)
    («at» : Std.Usize) :
    QF 460 (fun O => aspis_r1_cost_probe.multiproof.verify_counting_merged_loop (dig O) hash idx val n
      slot other «at» false 0#i32) :=
  qf_mono (qf_verify_counting_merged_loop hash idx val n slot other «at» false 0#i32)
    (by unfold μCM; first | decide | simp)

theorem qf_verify_counting_merged (hash : Unit) (root : Aeneas.Std.Array Std.U8 32#usize)
    (idx : Aeneas.Std.Array Std.U32 22#usize)
    (val : Aeneas.Std.Array (Aeneas.Std.Array Std.U8 32#usize) 22#usize) (n : Std.Usize)
    (slot : Slice Std.U8) :
    QF 460 (fun O => aspis_r1_cost_probe.multiproof.verify_counting_merged (dig O) hash root idx
      val n slot) := by
  unfold aspis_r1_cost_probe.multiproof.verify_counting_merged
  night_qf_walk [qf_verify_counting_merged_loop_init]

end AspisE2E.PortH.Night.QueryForm.X1
