import E2EPortHNightQueryFormVerifierB3

/-!
# E2EPortHNightQueryFormVerifierB4 — the four digest-calling loops and the Merkle / final-round parts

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

abbrev MTState := core.slice.iter.Iter Std.U64 × Aeneas.Std.Array Std.U32 22#usize ×
  Aeneas.Std.Array (Aeneas.Std.Array Std.U8 32#usize) 22#usize × Std.Usize

/-- Remaining keys of the tree loop. -/
def μMT (x : MTState) : Nat := x.1.slice.len.val - x.1.i
/-- Calls of one iteration: one leaf hash per key, the multiproof check on the final step. -/
def cMT (x : MTState) : Nat := if x.1.i < x.1.slice.len then 1 else 460
/-- Potential: remaining keys plus the final multiproof check. -/
def ΦMT (x : MTState) : Nat := (x.1.slice.len.val - x.1.i) + 460

theorem qf_merged_tree_loop (proof : Slice Std.U8) (root : Aeneas.Std.Array Std.U8 32#usize)
    (tree : Std.Usize) (hash : Unit) (iter : core.slice.iter.Iter Std.U64)
    (idx : Aeneas.Std.Array Std.U32 22#usize)
    (val : Aeneas.Std.Array (Aeneas.Std.Array Std.U8 32#usize) 22#usize) (d : Std.Usize) :
    QF (ΦMT (iter, idx, val, d)) (fun O =>
      aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop (dig O) iter proof root tree
        hash idx val d) := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop
  refine qf_loop_pot _ μMT cMT ΦMT ?_ ?_ ?_ (iter, idx, val, d)
  · intro a
    obtain ⟨iter1, idx1, val1, d1⟩ := a
    try dsimp only
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body
    unfold cMT
    by_cases hlt : iter1.i < iter1.slice.len
    · rw [if_pos hlt, slice_next_lt _ hlt]
      simp only [Aeneas.Std.bind_ok]
      night_qf_walk [qf_verifier_candidate_batch_leaf]
    · rw [if_neg hlt, slice_next_ge _ hlt]
      simp only [Aeneas.Std.bind_ok]
      night_qf_walk [qf_verify_counting_merged]
  · intro O a a' h
    obtain ⟨iter1, idx1, val1, d1⟩ := a
    try dsimp only at h
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree_loop.body at h
    obtain ⟨⟨o, it2⟩, hn, h⟩ := (bind_eq_ok_iff' _ _ _).mp h
    try dsimp only at h
    cases o with
    | none =>
      night_post_walk h
      night_post_close h
    | some key =>
      obtain ⟨hlt, hit⟩ := slice_next_some _ _ _ hn
      subst hit
      try dsimp only at h
      night_post_walk h
      night_post_close h
      all_goals (
        unfold μMT cMT ΦMT
        try dsimp only
        rw [if_pos hlt]
        omega)
  · intro a
    unfold cMT ΦMT
    split <;> omega

theorem qf_merged_tree (proof : Slice Std.U8) (keys : Aeneas.Std.Array Std.U64 22#usize)
    (root : Aeneas.Std.Array Std.U8 32#usize) (tree : Std.Usize) (hash : Unit) :
    QF 482 (fun O => aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree (dig O) proof keys
      root tree hash) := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.merged_tree
  refine qf_mono (qf_bind (B1 := 0) (B2 := 482) (qf_pure 0 _) (fun iter hit => ?_)) (by omega)
  obtain ⟨_, hit⟩ := hit
  have hlen := into_iter_len _ _ hit
  exact qf_mono (qf_merged_tree_loop _ _ _ _ _ _ _ _) (by
    unfold ΦMT
    have : (22#usize : Std.Usize).val = 22 := by first | decide | simp
    dsimp only
    omega)

end AspisE2E.PortH.Night.QueryForm.X1
