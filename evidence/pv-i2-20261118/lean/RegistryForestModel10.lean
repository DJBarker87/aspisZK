import RegistryFilter10
import RegistrySparse10
import ScheduleInventory9
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding
open aspis_statement.pool_v1.pair_forest_hiding
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def legacyNonPath10 : List PoolV1PairCopyRowLinkV1 := legacyRows10.filter keepScheduled10

def legacyNonPathVec10 : alloc.vec.Vec PoolV1PairCopyRowLinkV1 :=
  alloc.vec.Vec.from legacyNonPath10 (by
    have hp := alloc.vec.Vec.property legacyVec10
    have hf := List.length_filter_le keepScheduled10 legacyRows10
    change legacyNonPath10.length ≤ Usize.max
    unfold legacyNonPath10
    change legacyRows10.length ≤ Usize.max at hp
    omega)

theorem stripped_legacy10 (platform : I1.PlatformWord64) :
    links_without_private_paths (alloc.vec.Vec.deref legacyVec10) = ok legacyNonPathVec10 := by
  obtain ⟨out,h,vals⟩ := stripped_schedule_total10 platform (alloc.vec.Vec.deref legacyVec10) (by decide)
  have eq : out = legacyNonPathVec10 := by
    apply alloc.vec.Vec.ext
    rw [vals]
    rfl
  simpa only [eq] using h

theorem legacy_non_path_count10 : legacyNonPath10.length = 64 := by decide

def shiftScheduled10 (x : PoolV1PairCopyRowLinkV1) : PoolV1PairCopyRowLinkV1 :=
  {x with
    producer_row := if 864 ≤ x.producer_row.val then x.producer_row.wrapping_add 48#u16 else x.producer_row,
    consumer_row := if 864 ≤ x.consumer_row.val then x.consumer_row.wrapping_add 48#u16 else x.consumer_row}

def forestBeforeRows10 : List PoolV1PairCopyRowLinkV1 := legacyNonPath10.map shiftScheduled10

def forestModelRows10 : List PoolV1PairCopyRowLinkV1 := forestBeforeRows10 ++ pathRowsList9 24

theorem forest_model_length10 : forestModelRows10.length = 136 := by decide

#print axioms stripped_legacy10
#print axioms legacy_non_path_count10
#print axioms forest_model_length10
end I2
