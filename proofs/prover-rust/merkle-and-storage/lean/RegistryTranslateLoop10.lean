import RegistryTupleReturn10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

theorem translate_loop_total10 (iter : core.slice.iter.IterMut PoolV1PairTupleLimbV1)
    (back : core.slice.iter.IterMut PoolV1PairTupleLimbV1 → core.slice.iter.IterMut PoolV1PairTupleLimbV1)
    (hi : iter.i ≤ iter.slice.val.length) : translate_aux_tuple_loop iter back ⦃ _ => True ⦄ := by
  unfold translate_aux_tuple_loop
  apply loop.spec_decr_nat (fun s => iter.slice.val.length-s.1.i)
    (fun s => s.1.slice = iter.slice ∧ s.1.i ≤ iter.slice.val.length)
  · rintro ⟨current,back⟩ ⟨hs,hi⟩
    dsimp only at hs hi ⊢
    unfold translate_aux_tuple_loop.body
    by_cases hit : current.i < current.slice.val.length
    · have bound : current.i < iter.slice.val.length := by simpa only [hs] using hit
      have hnext : current.i < current.slice.len := by simpa [Slice.len] using hit
      simp only [core.slice.iter.IteratorIterMut.next,hnext,↓reduceDIte,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      cases hl : current.slice.val[current.i] with
      | Zero =>
        simp [hl,lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry,spec_ok,hs]
        omega
      | Cell source offset =>
        simp only [hl,lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
        try dsimp only
        split <;> simp [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry,spec_ok,hs] <;> omega
    · have hnext : ¬current.i < current.slice.len := by simpa [Slice.len] using hit
      simp [core.slice.iter.IteratorIterMut.next,hit,Slice.len,hnext,Aeneas.Std.uncurry,bind_tc_eq,bind_ok,spec_ok]
  · exact ⟨rfl,hi⟩

#print axioms translate_loop_total10
end I2
