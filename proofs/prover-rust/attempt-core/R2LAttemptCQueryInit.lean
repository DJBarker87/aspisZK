import R2LAttemptCQueryHistory
import Aeneas.Std.RangeIter

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The concrete source initializer supplies zero counters and all 22 zero slots. -/
def queryInitial : QueryScan :=
  { accepted := Array.repeat 22#usize 0#u32, accepted_len := 0#usize, draws := 0#usize }

theorem query_scan_default_spec :
    aspis_core.r0_transcript.QueryScan.Insts.CoreDefaultDefault.default = ok queryInitial := by
  simp! only [aspis_core.r0_transcript.QueryScan.Insts.CoreDefaultDefault.default,
    core.default.DefaultArray.default, core.default.DefaultU32, core.default.DefaultU32.default,
    core.default.DefaultUsize.default, bind_tc_ok, bind_ok, queryInitial]
  rfl

/-- Turn a total native WP into an explicit Result equation without assuming success. -/
theorem query_spec_result {A : Type} {m : Result A} {p : A → Prop}
    (h : WP.spec m p) : ∃ value, m = ok value ∧ p value := by
  cases m with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp h⟩
  | div => exact (WP.spec_div.mp h).elim
  | vis effect k => exact (WP.spec_vis effect k |>.mp h).elim

/-- The iterator's successful next is unique. Only a small entered index is
needed here; larger indices fail the block read before their successor is used. -/
theorem query_range_next_small (platform : I1.PlatformWord64)
    (iter : core.ops.range.Range Usize) (entered : iter.start.val < iter.end.val)
    (small : iter.start.val < 8) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
      ok (some iter.start, { start := Usize.wrapping_add iter.start 1#usize, «end» := iter.end }) := by
  obtain ⟨⟨opt, next⟩, run, value, start, finish⟩ := query_spec_result
    (core.iter.range.IteratorRange.next_Usize_some_spec iter entered)
  have inc : (Usize.wrapping_add iter.start 1#usize).val = iter.start.val + 1 := by
    simpa only [show (1#usize).val = 1 from rfl] using
      I2.wrap_add_small platform iter.start 1#usize (by change iter.start.val + 1 < 65536; omega)
  have same : next = { start := Usize.wrapping_add iter.start 1#usize, «end» := iter.end } := by
    cases next with
    | mk s e =>
      dsimp only at start finish
      have hs : s = Usize.wrapping_add iter.start 1#usize := by apply UScalar.eq_of_val_eq; omega
      cases hs; cases finish; rfl
  simpa only [value, same] using run

theorem query_range_next_stopped (iter : core.ops.range.Range Usize)
    (stopped : iter.end.val ≤ iter.start.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = ok (none, iter) := by
  obtain ⟨⟨opt, next⟩, run, value, same⟩ := query_spec_result
    (core.iter.range.IteratorRange.next_Usize_none_spec iter stopped)
  simpa only [value, same] using run

#print axioms query_spec_result
#print axioms query_scan_default_spec
#print axioms query_range_next_small
#print axioms query_range_next_stopped
end PTOP.R2L.C
end
