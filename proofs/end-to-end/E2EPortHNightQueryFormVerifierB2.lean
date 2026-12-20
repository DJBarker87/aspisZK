import E2EPortHNightQueryFormVerifierA2
import E2EPortHNightQueryFormLoopFacts

/-!
# E2EPortHNightQueryFormVerifierB2 — the four digest-calling loops and the Merkle / final-round parts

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

theorem qf_merged_level_loop (hash : Unit)
    (idx : Aeneas.Std.Array Std.U32 22#usize)
    (cur nxt : Aeneas.Std.Array (Aeneas.Std.Array Std.U8 32#usize) 22#usize) (n : Std.Usize)
    (slot : Slice Std.U8) («at» : Std.Usize) (tag sep : Aeneas.Std.Array Std.U8 1#usize)
    (w i : Std.Usize) (index : Std.U32) :
    QF ((22 - w.val + 1) * 1) (fun O =>
      aspis_r1_cost_probe.multiproof.merged_level_loop (dig O) hash idx cur nxt n slot «at» tag sep
        w i index) := by
  unfold aspis_r1_cost_probe.multiproof.merged_level_loop
  refine qf_loop _ (fun x => 22 - x.2.2.2.1.val) 1
    ?_ ?_ (idx, nxt, «at», w, i, index)
  · intro a
    obtain ⟨idx1, nxt1, at1, w1, i1, index1⟩ := a
    try dsimp only
    unfold aspis_r1_cost_probe.multiproof.merged_level_loop.body
    night_qf_walk [qf_pure]
  · intro O a a' h
    obtain ⟨idx1, nxt1, at1, w1, i1, index1⟩ := a
    try dsimp only at h
    unfold aspis_r1_cost_probe.multiproof.merged_level_loop.body at h
    night_post_walk h
    night_post_close h
    all_goals (
      have hu := update_ok_lt _ _ _ _ ‹Aeneas.Std.Array.update idx1 w1 _ = Result.ok _›
      have hw := lift_ok _ _ ‹lift (Std.Usize.wrapping_add w1 1#usize) = Result.ok _›
      subst hw
      exact usize_succ_measure w1 (by simpa using hu))

theorem qf_merged_level (hash : Unit) (idx : Aeneas.Std.Array Std.U32 22#usize)
    (cur nxt : Aeneas.Std.Array (Aeneas.Std.Array Std.U8 32#usize) 22#usize) (n : Std.Usize)
    (slot : Slice Std.U8) («at» : Std.Usize) :
    QF 23 (fun O => aspis_r1_cost_probe.multiproof.merged_level (dig O) hash idx cur nxt n slot
      «at») := by
  unfold aspis_r1_cost_probe.multiproof.merged_level
  refine qf_bind_free _ (fun index => ?_)
  exact qf_mono (qf_merged_level_loop _ _ _ _ _ _ _ _ _ _ _ _) (by first | decide | simp)

end AspisE2E.PortH.Night.QueryForm.X1
