import I3HighRangesModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem sum_high_ranges_loop (cloneRow : StdRangeCloneUsize19)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (ranges : Slice (core.ops.range.Range Usize)) (initial out : aspis_core.field.QM31)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (ci : CanonQM31 initial)
    (shape : ∀ r ∈ ranges.val, r.start.val ≤ r.end.val ∧ r.end.val ≤ 64)
    (high : Nat → Polynomial QM31Exact) (pinit : Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ j, j < 64 → (high j).eval x=absQM31 selectors.high[j]!)
    (ei : pinit.eval x=absQM31 initial)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0
      {slice:=ranges,i:=0} selectors initial=ok out) :
    CanonQM31 out ∧ absQM31 out=(pinit+highRangesPolynomial high ranges ranges.val.length).eval x := by
  apply I1.loop_return_invariant
    (fun s => aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body s.1 s.2.1 s.2.2)
    (fun s => s.1.slice=ranges ∧ s.1.i ≤ ranges.val.length ∧ s.2.1=selectors ∧ CanonQM31 s.2.2 ∧
      absQM31 s.2.2=(pinit+highRangesPolynomial high ranges s.1.i).eval x)
    (fun q => CanonQM31 q ∧ absQM31 q=(pinit+highRangesPolynomial high ranges ranges.val.length).eval x)
    ?_ ({slice:=ranges,i:=0},selectors,initial)
    (by refine ⟨rfl,by change 0 ≤ ranges.val.length; omega,rfl,ci,?_⟩; simpa [highRangesPolynomial] using ei.symm) out success
  rintro ⟨it,sel,sum⟩ ⟨eit,hi,esel,cs,es⟩ flow hh
  dsimp only at eit hi esel cs es
  subst sel
  rcases it with ⟨s,k⟩
  dsimp only at eit hi es ⊢
  subst s
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high_loop0.body at hh
  by_cases hk : k < ranges.val.length
  · simp only [slice_iterator_step ranges k hk,bind_ok] at hh
    obtain ⟨cloned,hcloned,hh⟩ := I1.bind_returns _ _ _ hh
    have eclone := cloneRow ranges.val[k] cloned hcloned
    subst cloned
    obtain ⟨pair,hpair,hh⟩ := I1.bind_returns _ _ _ hh
    rcases pair with ⟨sel1,sum1⟩
    cases Result.ok_injective hh
    have sh := shape ranges.val[k] (List.getElem_mem hk)
    obtain ⟨esel1,cs1,es1⟩ := sum_high_range_polynomial selectors ranges.val[k] sum (sel1,sum1)
      ch cs sh.1 sh.2 high (pinit+highRangesPolynomial high ranges k) x eh es.symm hpair
    dsimp only at esel1 cs1 es1
    refine ⟨rfl,by change k+1 ≤ ranges.val.length; omega,esel1,cs1,?_⟩
    rw [es1,highRangesPolynomial_succ,rangeAt_read ranges k hk,add_assoc]
  · have hd : ranges.val.length ≤ k := by omega
    simp only [slice_iterator_done ranges k hd,bind_ok] at hh
    cases Result.ok_injective hh
    exact ⟨cs,by simpa only [show k=ranges.val.length by omega] using es⟩

theorem sum_high_polynomial (cloneRow : StdRangeCloneUsize19)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors)
    (ranges : Slice (core.ops.range.Range Usize)) (out : aspis_core.field.QM31)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q)
    (shape : ∀ r ∈ ranges.val, r.start.val ≤ r.end.val ∧ r.end.val ≤ 64)
    (high : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ j, j < 64 → (high j).eval x=absQM31 selectors.high[j]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high selectors ranges=ok out) :
    CanonQM31 out ∧ absQM31 out=(highRangesPolynomial high ranges ranges.val.length).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.sum_high at success
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at success
  obtain ⟨co,eo⟩ := sum_high_ranges_loop cloneRow selectors ranges aspis_core.field.QM31.ZERO out ch
    (by simp [aspis_core.field.QM31.ZERO,CanonQM31,CanonCM31,CanonM31,P]) shape high 0 x eh
    (by simp [absQM31_zero]) success
  exact ⟨co,by simpa only [zero_add] using eo⟩

#print axioms sum_high_ranges_loop
#print axioms sum_high_polynomial
end I3
