import RegistryTranslateLoop10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_forest_trace
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result

theorem translate_aux_tuple_total10 (tuple : PoolV1PairCopyTupleV1) :
    ∃ out, translate_aux_tuple tuple = ok out ∧
      out.row = if 864 ≤ tuple.row.val then tuple.row.wrapping_add 48#u16 else tuple.row := by
  have total : translate_aux_tuple tuple ⦃ out =>
      out.row = if 864 ≤ tuple.row.val then tuple.row.wrapping_add 48#u16 else tuple.row ⦄ := by
    unfold translate_aux_tuple
    simp only [lift,bind_tc_eq,bind_ok,ge_iff_le,UScalar.le_equiv,
      core.convert.num.FromUsizeU16.from_val_eq, show (864#usize).val = 864 from rfl]
    split_ifs <;> simp only [bind_tc_eq,bind_ok,
      MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
      core.slice.Slice.iter_mut,Aeneas.Std.uncurry]
    all_goals
      apply spec_bind (translate_loop_total10 _ _ (by simp))
      intro back _
      simp [bind_tc_eq,bind_ok,spec_ok]
  exact spec_return7 _ _ total

#print axioms translate_aux_tuple_total10
end I2
