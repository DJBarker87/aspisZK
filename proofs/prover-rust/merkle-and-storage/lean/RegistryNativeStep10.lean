import RegistryNativeModel10
import RegistryWords10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
unseal Result
attribute [local step] legacy_tuple_cells_spec10 legacy_aux_tuple_spec10

theorem legacy_registry_body_total10
    (iter next : alloc.vec.into_iter.IntoIter PoolV1PairCopyRowLinkV1)
    (scheduled : PoolV1PairCopyRowLinkV1) (output : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (hnext : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some scheduled,next))
    (shape : LegacyRowConsistent10 scheduled) (cap : output.val.length < Usize.max) :
    build_pool_v1_pair_copy_registry_v1_loop.body iter output ⦃ cf =>
      ∃ out link, cf = .cont (next,out) ∧ out.val = output.val ++ [link] ∧ NativeRowImage10 scheduled link ⦄ := by
  unfold build_pool_v1_pair_copy_registry_v1_loop.body
  rw [hnext]
  simp only [bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
  cases scheduled with
  | mk kind pr cr =>
    cases kind <;> simp only [LegacyRowConsistent10] at shape
    all_goals
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      try split
    all_goals
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      try split
    all_goals
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      try split
    all_goals
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      step*
      try simp only [lift,bind_tc_eq,bind_ok,Aeneas.Std.uncurry]
      try split
    all_goals
      step* <;> simp_all [NativeRowImage10,u16_usize_roundtrip10,cast_u16_word10,u16n9]

    all_goals
      repeat' constructor
      all_goals apply UScalar.eq_of_val_eq <;> simp

#print axioms legacy_registry_body_total10
end I2
