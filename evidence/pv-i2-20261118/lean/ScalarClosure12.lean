import ScalarForest12
import ScalarWords12
import TupleValues12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_tree_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem scalar_family_paired12 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) (hcan : I1.CanonicalCompilation c)
    (storage : CompilationStorage c) : FamilyPaired .scalar c := by
  intro registry hr link hl hk weight hw hnz
  have shape := registry_scalar_shape12 platform registry hr link hl hk
  have words := scalar_words12 std platform c storage
  cases he : link.kind <;> simp only [he,familyOf,reduceCtorEq] at hk
  all_goals
    simp only [LegacyScalarShape12,he] at shape
    obtain ⟨hp,hc⟩ := shape
    apply simple_tuple_equal12 platform c hcan _ _ _ _ _ link.producer link.consumer
      (by decide) (by decide) (by decide) (by decide) (by decide) hp hc
  · simpa only [show (0#usize).val = 0 from rfl, show (2#usize).val = 2 from rfl, show (6#usize).val = 6 from rfl, show (8#usize).val = 8 from rfl, show (11#usize).val = 11 from rfl, show (12#usize).val = 12 from rfl, show (28#usize).val = 28 from rfl, show (44#usize).val = 44 from rfl, show (60#usize).val = 60 from rfl, show (412#usize).val = 412 from rfl, show (428#usize).val = 428 from rfl, Nat.zero_add] using words.1
  · simpa only [show (0#usize).val = 0 from rfl, show (2#usize).val = 2 from rfl, show (6#usize).val = 6 from rfl, show (8#usize).val = 8 from rfl, show (11#usize).val = 11 from rfl, show (12#usize).val = 12 from rfl, show (28#usize).val = 28 from rfl, show (44#usize).val = 44 from rfl, show (60#usize).val = 60 from rfl, show (412#usize).val = 412 from rfl, show (428#usize).val = 428 from rfl, Nat.zero_add] using words.2.1
  · simpa only [show (0#usize).val = 0 from rfl, show (2#usize).val = 2 from rfl, show (6#usize).val = 6 from rfl, show (8#usize).val = 8 from rfl, show (11#usize).val = 11 from rfl, show (12#usize).val = 12 from rfl, show (28#usize).val = 28 from rfl, show (44#usize).val = 44 from rfl, show (60#usize).val = 60 from rfl, show (412#usize).val = 412 from rfl, show (428#usize).val = 428 from rfl, Nat.zero_add] using words.2.2.1
  · simpa only [show (0#usize).val = 0 from rfl, show (2#usize).val = 2 from rfl, show (6#usize).val = 6 from rfl, show (8#usize).val = 8 from rfl, show (11#usize).val = 11 from rfl, show (12#usize).val = 12 from rfl, show (28#usize).val = 28 from rfl, show (44#usize).val = 44 from rfl, show (60#usize).val = 60 from rfl, show (412#usize).val = 412 from rfl, show (428#usize).val = 428 from rfl, Nat.zero_add] using words.2.2.2

theorem scalarClosure12 (std : StdRangeInclusiveContains) : ScalarClosure := by
  intro platform
  constructor
  · intro p w ctx s c h
    exact scalar_family_paired12 std platform c
      ((I1.i1_target platform).1 p w ctx s c h) (transfer_storage p w ctx s c h)
  · intro p w ctx s c h
    exact scalar_family_paired12 std platform c
      ((I1.i1_target platform).2 p w ctx s c h) (withdrawal_storage p w ctx s c h)

#print axioms scalar_family_paired12
#print axioms scalarClosure12
end I2
