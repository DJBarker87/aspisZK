import TupleTotal7
import TweakCancel6
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

theorem registry_tuple_loop_total10 (row start count : Usize) (hc : count.val ≤ 16)
    tweak bank (limbs : Array PoolV1PairTupleLimbV1 16#usize) :
    aspis_statement.pool_v1.pair_forest_trace.tuple_cells_loop
      {start := 0#usize, «end» := count} row start count tweak bank limbs ⦃ _ => True ⦄ := by
  unfold aspis_statement.pool_v1.pair_forest_trace.tuple_cells_loop
  apply loop.spec_decr_nat (fun s => count.val-s.1.start.val)
    (fun s => s.1.start.val ≤ count.val ∧ s.1.end = count)
  · rintro ⟨iter,limbs⟩ ⟨hi,he⟩
    dsimp only at hi he ⊢
    unfold aspis_statement.pool_v1.pair_forest_trace.tuple_cells_loop.body
    apply spec_bind (show core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃
        (opt : Option Usize) (it' : core.ops.range.Range Usize) =>
          (if iter.start.val < iter.end.val then opt = some iter.start ∧ it'.start.val = iter.start.val+1
           else opt = none ∧ it'.start = iter.start) ∧ it'.end = iter.end ⦄ from by
      simpa only [core.iter.range.StepUsize] using
        (core.iter.range.IteratorRange.next_UScalar_spec
          (cloneInst := core.clone.CloneUsize) (partialOrdInst := core.cmp.PartialOrdUsize)
          (by intro x; rfl) (by intro a b; rfl) iter))
    rintro ⟨opt,it'⟩ ⟨info,hend⟩
    by_cases hit : iter.start.val < iter.end.val
    · rw [if_pos hit] at info
      obtain ⟨rfl,hstep⟩ := info
      have lb : iter.start.val < 16 := by rw [he] at hit; omega
      by_cases eq : Usize.wrapping_add iter.start 1#usize = count
      all_goals cases tweak <;> simp only [eq,Bool.false_eq_true,Bool.true_eq,↓reduceIte,lift,bind_tc_eq,bind_ok,
        negative_tweak,Aeneas.Std.uncurry]
      all_goals
        apply spec_bind (Array.update_spec limbs iter.start _ (by simpa [Array.length] using lb))
        intro output _
        try simp only [spec_ok]
        refine ⟨⟨by rw [hstep]; rw [he] at hit; omega,hend.trans he⟩,?_⟩
        rw [hstep,he] at *
        omega
    · rw [if_neg hit] at info
      obtain ⟨rfl,_⟩ := info
      simp [bind_tc_eq,bind_ok,spec_ok]
  · simp

#print axioms registry_tuple_loop_total10
end I2
