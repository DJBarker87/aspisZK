import ValidJoin49an
namespace I3
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace
open aspis_statement.pool_v1.pair_tree_hiding
open I2
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
/-- All non-path family shapes from one literal scheduled link.
ADDED link and row equations are local facts supplied by literal_link_exists49. -/
theorem literal_shapes49 (s : PoolV1PairCopyRowLinkV1) (hs : s ∈ forestModelRows10)
    (id : U16) (link : CLink) (added_link49 : LinkIs25 s id link)
    (added_rows49 : link.producer.row = s.producer_row ∧ link.consumer.row = s.consumer_row) :
    (LegacyCarryShape12 link ∧ CarryTable12 link) ∧ LegacyScalarShape12 link ∧
    (ForestValueShape12 link ∧ ForestValueTable12 link) ∧ ForestOccupancyShape12 link ∧
    (LegacyAppendShape12 link ∧ AppendTable12 link) := by
  obtain ⟨_,_,hkind,hw,hp,hc⟩ := added_link49
  rw [← legacy_tuple_cells_eq_forest10] at hp hc
  have hmeta := scheduled_rows49 s hs
  have cast11 : UScalar.cast .Usize (11#u16) = 11#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast28 : UScalar.cast .Usize (28#u16) = 28#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast12 : UScalar.cast .Usize (12#u16) = 12#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast412 : UScalar.cast .Usize (412#u16) = 412#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast44 : UScalar.cast .Usize (44#u16) = 44#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast428 : UScalar.cast .Usize (428#u16) = 428#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast60 : UScalar.cast .Usize (60#u16) = 60#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast1008 : UScalar.cast .Usize (1008#u16) = 1008#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast1014 : UScalar.cast .Usize (1014#u16) = 1014#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast1010 : UScalar.cast .Usize (1010#u16) = 1010#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast1012 : UScalar.cast .Usize (1012#u16) = 1012#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast1015 : UScalar.cast .Usize (1015#u16) = 1015#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast64 : UScalar.cast .Usize (64#u16) = 64#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast1017 : UScalar.cast .Usize (1017#u16) = 1017#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast913 : UScalar.cast .Usize (913#u16) = 913#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast523 : UScalar.cast .Usize (523#u16) = 523#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast1018 : UScalar.cast .Usize (1018#u16) = 1018#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast475 : UScalar.cast .Usize (475#u16) = 475#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast540 : UScalar.cast .Usize (540#u16) = 540#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  have cast528 : UScalar.cast .Usize (528#u16) = 528#usize := UScalar.eq_of_val_eq (by rw [cast_usize_val25]; rfl)
  cases hk : s.kind <;>
    simp_all [LegacyCarryShape12,CarryTable12,LegacyScalarShape12,ForestValueShape12,
      ForestValueTable12,ForestOccupancyShape12,LegacyAppendShape12,AppendTable12,
      ScheduledRows49,params25,wOfKind25,carryWeight12]

#print axioms literal_shapes49
end I3
