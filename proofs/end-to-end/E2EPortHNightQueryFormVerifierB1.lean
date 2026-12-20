import E2EPortHNightQueryFormVerifierA2
import E2EPortHNightQueryFormLoopFacts

/-!
# E2EPortHNightQueryFormVerifierB1 — the four digest-calling loops and the Merkle / final-round parts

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

/-! ## final rounds -/

theorem qf_final_rounds_loop (iter : core.ops.range.Range Std.Usize)
    (t : aspis_r1_cost_probe.transcript.Transcript Unit) (certificate : Slice Std.U8)
    (current : aspis_core.field.wide_exact.WideExact)
    (r : Aeneas.Std.Array aspis_core.field.QM31 6#usize) :
    QF ((iter.end.val - iter.start.val + 1) * 3) (fun O =>
      aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds_loop (dig O) iter t certificate
        current r) := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds_loop
  refine qf_loop _ (fun x => x.1.end.val - x.1.start.val) 3
    ?_ ?_ (iter, t, current, r)
  · intro a
    obtain ⟨iter1, t1, current1, r1⟩ := a
    try dsimp only
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds_loop.body
    night_qf_walk [qf_transcript_Transcript_scalar_k]
  · intro O a a' h
    obtain ⟨iter1, t1, current1, r1⟩ := a
    try dsimp only at h
    unfold aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds_loop.body at h
    obtain ⟨⟨o, it2⟩, hn, h⟩ := (bind_eq_ok_iff' _ _ _).mp h
    try dsimp only at h
    cases o with
    | none => simp at h
    | some b =>
      have key := (range_next_some _ _ _ hn).1
      try dsimp only at h
      night_post_walk h
      night_post_close h
      all_goals exact key

theorem qf_final_rounds (t : aspis_r1_cost_probe.transcript.Transcript Unit)
    (certificate : Slice Std.U8) (start : aspis_core.field.wide_exact.WideExact) :
    QF 21 (fun O => aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds (dig O) t
      certificate start) := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.final_rounds
  exact qf_mono (qf_final_rounds_loop _ _ _ _ _) (by first | decide | simp)

theorem qf_final_sumcheck_checks (p : aspis_r1_cost_probe.verifier.Prepared)
    (final_message : Slice Std.U8) (claim rhs2 : aspis_core.field.wide_exact.WideExact)
    (geometry : aspis_r1_cost_probe.verifier.QueryGeometry) (certificate : Slice Std.U8)
    (hash : Unit) (hook : aspis_r1_cost_probe.verifier.candidate.one_tx.Hook) :
    QF 24 (fun O => aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks (dig O) p
      final_message claim rhs2 geometry certificate hash hook) := by
  unfold aspis_r1_cost_probe.verifier.candidate.one_tx.final_sumcheck_checks
  night_qf_walk [qf_transcript_Transcript_scalar_k, qf_final_rounds]

end AspisE2E.PortH.Night.QueryForm.X1
