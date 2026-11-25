import RegistryStart10
import RegistryAppendRows10
import RegistrySourceRows10
import RegistrySparse10
import RegistryWords10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

def legacyPrefixVec10 (n : Nat) : alloc.vec.Vec PoolV1PairCopyRowLinkV1 :=
  alloc.vec.Vec.from (legacyRows10.take n) (by
    have hm := alloc.vec.Vec.property legacyVec10
    change legacyRows10.length ≤ Usize.max at hm
    simp only [List.length_take]
    omega)

theorem legacy_schedule_to_tail10 (platform : I1.PlatformWord64) :
    build_pool_v1_pair_copy_row_schedule_v1 =
      build_pool_v1_pair_copy_row_schedule_v1_loop1
        {start := 21#usize, «end» := 21#usize} (legacyPrefixVec10 74) := by
  rw [legacy_schedule_start10 platform]
  obtain ⟨out,h,vals⟩ := legacy_path_prefix10 platform legacyStartVec10 (by rfl)
  have eq : out = legacyPrefixVec10 74 := by
    apply alloc.vec.Vec.ext
    rw [vals]
    rfl
  simpa only [eq] using h

theorem legacy_source_concrete10 (platform : I1.PlatformWord64) :
    build_pool_v1_pair_copy_row_schedule_v1_loop1_loop0
      (legacyPrefixVec10 74) valueRowsArgs10 0#usize = ok (legacyPrefixVec10 77) := by
  obtain ⟨out,h,vals⟩ := legacy_source_rows10 platform (legacyPrefixVec10 74) (by rfl)
  have eq : out = legacyPrefixVec10 77 := by
    apply alloc.vec.Vec.ext
    rw [vals]
    rfl
  simpa only [eq] using h

theorem legacy_append_concrete10 (platform : I1.PlatformWord64) :
    build_pool_v1_pair_copy_row_schedule_v1_loop1_loop1
      {start := 0#usize, «end» := 20#usize} (legacyPrefixVec10 87) = ok legacyVec10 := by
  obtain ⟨out,h,vals⟩ := legacy_append_rows10 platform (legacyPrefixVec10 87) (by rfl)
  have eq : out = legacyVec10 := by
    apply alloc.vec.Vec.ext
    rw [vals]
    rfl
  simpa only [eq] using h

#print axioms legacy_schedule_to_tail10
#print axioms legacy_source_concrete10
#print axioms legacy_append_concrete10
end I2
