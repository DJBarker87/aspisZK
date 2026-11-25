import EndpointBudget10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result


def EndpointSafe10 (xs : List PoolV1PairCopyRowLinkV1) : Prop :=
  (∀ x ∈ xs, x.producer_row.val < 1024 ∧ x.consumer_row.val < 1024) ∧
  (∀ r, rowCount10 (·.producer_row) xs r ≤ 2 ∧ rowCount10 (·.consumer_row) xs r ≤ 2)

theorem trace_rows_value10 :
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_ROWS = ok 1024#usize := by
  obtain ⟨v,hv,hval,hbits⟩ := spec_return7 _ _
    (Usize.ShiftLeft_IScalar_spec 1#usize 10#i32 (by scalar_tac) (by rcases System.Platform.numBits_eq with h | h <;> simp [h]))
  have ev : v = 1024#usize := by
    apply UScalar.eq_of_val_eq
    rcases System.Platform.numBits_eq with h | h <;>
      simpa [Usize.size,Usize.numBits,h] using hval
  simpa only [aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TRACE_ROWS,ev] using hv

theorem endpoint_counts_loop_total10 (links : Slice PoolV1PairCopyRowLinkV1)
    (bounds : ∀ x ∈ links.val, x.producer_row.val < 1024 ∧ x.consumer_row.val < 1024)
    (iter : core.slice.iter.Iter PoolV1PairCopyRowLinkV1) (p c : Array U8 1024#usize)
    (hs : iter.slice = links) (hi : iter.i ≤ links.val.length)
    (hp : CounterBudget10 (·.producer_row) (links.val.drop iter.i) p)
    (hc : CounterBudget10 (·.consumer_row) (links.val.drop iter.i) c) :
    endpoint_counts_loop iter p c ⦃ r => ∃ pc, r = .Ok pc ⦄ := by
  unfold endpoint_counts_loop
  apply loop.spec_decr_nat (fun s => links.val.length-s.1.i)
    (fun s => s.1.slice = links ∧ s.1.i ≤ links.val.length ∧
      CounterBudget10 (·.producer_row) (links.val.drop s.1.i) s.2.1 ∧
      CounterBudget10 (·.consumer_row) (links.val.drop s.1.i) s.2.2)
  · rintro ⟨iter,p,c⟩ ⟨hs,hi,hp,hc⟩
    dsimp only at hs hi hp hc ⊢
    cases iter with
    | mk slice i =>
      dsimp only at hs hi hp hc ⊢
      subst slice
      unfold endpoint_counts_loop.body
      by_cases hit : i < links.val.length
      · have hn := List.drop_eq_getElem_cons hit
        let x := links.val[i]
        have bx := bounds x (List.getElem_mem hit)
        have hp' : CounterBudget10 (·.producer_row) (x::links.val.drop (i+1)) p := by
          simpa only [hn] using hp
        have hc' : CounterBudget10 (·.consumer_row) (x::links.val.drop (i+1)) c := by
          simpa only [hn] using hc
        let pr := core.convert.num.FromUsizeU16.from x.producer_row
        let cr := core.convert.num.FromUsizeU16.from x.consumer_row
        have vp : pr.val = x.producer_row.val := by simp [pr]
        have vc : cr.val = x.consumer_row.val := by simp [cr]
        have bp : pr.val < 1024 := by omega
        have bc : cr.val < 1024 := by omega
        have np : ¬pr ≥ 1024#usize := by change ¬1024 ≤ pr.val; omega
        have nc : ¬cr ≥ 1024#usize := by change ¬1024 ≤ cr.val; omega
        have hnext : core.slice.iter.IteratorSliceIter.next {slice := links, i := i} =
            ok (some x,{slice := links,i := i+1}) := by
          simp [core.slice.iter.IteratorSliceIter.next,Slice.len,hit,x]
        rw [hnext]
        simp only [Aeneas.Std.uncurry,bind_tc_eq,bind_ok,lift,
          trace_rows_value10]
        try dsimp only
        change (do
          if pr ≥ 1024#usize then _ else _) ⦃ _ ⦄
        rw [if_neg np]
        apply spec_bind (Array.index_usize_spec p pr (by simpa [Array.length] using bp))
        intro pv hpv
        have ep : pv = p[x.producer_row.val]! := by
          rw [Array.getElem!_Nat_eq,← vp,List.getElem!_of_getElem? (List.getElem?_eq_getElem (by simpa [Array.length] using bp))]
          exact hpv
        have psmall : ¬pv ≥ 2#u8 := by
          rw [ep]
          change ¬2 ≤ (p[x.producer_row.val]!).val
          have := counter_head_bound10 _ _ _ _ hp' bx.1
          omega
        rw [if_neg psmall]
        try simp only [Aeneas.Std.uncurry,bind_tc_eq,lift,bind_ok]
        apply spec_bind (Array.index_mut_usize_spec p pr (by simpa [Array.length] using bp))
        rintro ⟨old,back⟩ ⟨hold,hback⟩
        try simp only [Aeneas.Std.uncurry,bind_tc_eq,lift,bind_ok]
        rw [if_neg nc]
        apply spec_bind (Array.index_usize_spec c cr (by simpa [Array.length] using bc))
        intro cv hcv
        have ec : cv = c[x.consumer_row.val]! := by
          rw [Array.getElem!_Nat_eq,← vc,List.getElem!_of_getElem? (List.getElem?_eq_getElem (by simpa [Array.length] using bc))]
          exact hcv
        have csmall : ¬cv ≥ 2#u8 := by
          rw [ec]
          change ¬2 ≤ (c[x.consumer_row.val]!).val
          have := counter_head_bound10 _ _ _ _ hc' bx.2
          omega
        rw [if_neg csmall]
        try simp only [Aeneas.Std.uncurry,bind_tc_eq,lift,bind_ok]
        apply spec_bind (Array.update_spec c cr (cv.wrapping_add 1#u8) (by simpa [Array.length] using bc))
        intro c' eqc
        simp only [spec_ok]
        try dsimp only [Aeneas.Std.uncurry]
        try dsimp only
        refine ⟨⟨by trivial,by omega,?_,?_⟩,by omega⟩
        · rw [hback,ep]
          exact counter_budget_set10 _ _ _ _ pr hp' bx.1 vp
        · rw [eqc,ec]
          exact counter_budget_set10 _ _ _ _ cr hc' bx.2 vc
      · have hn : ¬i < links.len := by simpa [Slice.len] using hit
        simp [core.slice.iter.IteratorSliceIter.next,Slice.len,hit,Aeneas.Std.uncurry,bind_tc_eq,spec_ok]
  · exact ⟨hs,hi,hp,hc⟩

#print axioms endpoint_counts_loop_total10
end I2
