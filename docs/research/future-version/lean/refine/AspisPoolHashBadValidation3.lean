import AspisPoolHashBadReconstruction3

/-! The bad root is rejected by the actual validator. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

theorem field_array_ne3 {N : Usize} (a b : Array U32 N) (ne : a ≠ b) :
    core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = .ok true := by
  have valNe : a.val ≠ b.val := by intro eq; exact ne (Aeneas.Std.Array.ext _ _ eq)
  simp only [core.array.equality.PartialEqArray.ne,field_array_eq3,bind_tc_eq,bind_ok,valNe,decide_false,Bool.false_eq_true,not_false_eq_true,decide_true]

theorem bad_append_root3 (h : Nat → Digest12) (bad : Digest12)
    (cell : aspis_statement.pool_v1.format.pool_v1_tree_parent (h 19) (h 0) = .ok bad) :
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
      ⟨524288#u64,bad,nextFrontier3 h⟩ (badEmpty3 h) (index3 19 (by decide)) = .ok (.Ok bad) := by
  apply reconstruct_loop_image3 _ _ 19 (by decide) (by scalar_tac) bad
  rw [bad_empty_read3 h 19 (by decide)]
  simpa only [badAt3,Nat.lt_irrefl,ite_false] using bad_append_root_loop3 h bad cell

theorem bad_validation_root3 (h : Nat → Digest12) (bad : Digest12)
    (cells : ∀ i < 20, aspis_statement.pool_v1.format.pool_v1_tree_parent (h i) (h i) = .ok (h (i+1))) :
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
      ⟨524288#u64,bad,nextFrontier3 h⟩ (badEmpty3 h) (0#usize) = .ok (.Ok (h 20)) := by
  have z : index3 0 (by decide) = (0#usize) := by
    apply UScalar.eq_of_val_eq
    simp only [index_val3,UScalar.ofNatCore_val_eq]
  rw [←z]
  apply reconstruct_loop_image3 _ _ 0 (by decide) (by scalar_tac) (h 20)
  rw [bad_empty_read3 h 0 (by decide)]
  simpa only [badAt3,show 0 < 19 from by decide,ite_true] using bad_validation_root_loop3 h cells

theorem bad_validation3 (h : Nat → Digest12) (bad : Digest12)
    (cells : ∀ i < 20, aspis_statement.pool_v1.format.pool_v1_tree_parent (h i) (h i) = .ok (h (i+1)))
    (different : h 20 ≠ bad) :
    IncrementalMerkleTreeV1.validate_with_empty_roots ⟨524288#u64,bad,nextFrontier3 h⟩ (badEmpty3 h) =
      .ok (.Err PoolV1TreeError.RootMismatch) := by
  obtain ⟨capacity,cap,value⟩ := spec_result capacity3
  unfold IncrementalMerkleTreeV1.validate_with_empty_roots IncrementalMerkleTreeV1.reconstruct_nonfull_root
  simp only [cap,bind_ok,show ¬(524288#u64) > capacity from by scalar_tac,ite_false,
    validate_shape3 _ _ _ (bad_next_shape3 h),ite_true,
    show ¬(524288#u64) = 0#u64 from by decide,
    show (524288#u64) < capacity from by scalar_tac,
    bad_validation_root3 h bad cells,core.result.Result.Insts.CoreOpsTry.branch,
    field_array_ne3 (h 20) bad different]

#print axioms field_array_ne3
#print axioms bad_append_root3
#print axioms bad_validation_root3
#print axioms bad_validation3
end AspisRefine.PoolHash3
end
