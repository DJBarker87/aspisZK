import ValidJoin49ag
import ScalarClosure12
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
/-- Scalar cell core extracted from scalar_family_paired12. ADDED shape is a
local constructor equation, to be supplied from literal scheduled descriptors. -/
theorem scalar_link_shape49 (std : StdRangeInclusiveContains) (platform : I1.PlatformWord64)
    (c : I1.Compilation) (hcan : I1.CanonicalCompilation c)
    (storage : CompilationStorage c) (link : PoolV1PairCopyLinkV1) (hk : familyOf link.kind = .scalar)
    (added_shape49 : LegacyScalarShape12 link) : LinkEqual c.trace link := by
  have shape := added_shape49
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


#print axioms scalar_link_shape49
end I3
