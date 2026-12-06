import AspisPoolHashAppendShape3
import AspisPoolHashBadValidation3

/-! Validation on the remaining canonical nonfull domain is exactly the
comparison against the root reconstructed from level zero. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

theorem validate_other_root3 (n : U64) (root expected : Digest12) (f : Frontier12) (empty : EmptyRoots12)
    (positive : 0 < n.val) (bound : n.val < 2^20) (shape : FrontierShape12 n f empty)
    (reconstruct : IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level ⟨n,root,f⟩ empty (0#usize) = .ok (.Ok expected))
    (different : expected ≠ root) :
    IncrementalMerkleTreeV1.validate_with_empty_roots ⟨n,root,f⟩ empty = .ok (.Err PoolV1TreeError.RootMismatch) := by
  obtain ⟨capacity,cap,value⟩ := spec_result capacity3
  unfold IncrementalMerkleTreeV1.validate_with_empty_roots IncrementalMerkleTreeV1.reconstruct_nonfull_root
  simp only [cap,bind_ok,show ¬n > capacity from by scalar_tac,ite_false,
    validate_shape3 n f empty shape,ite_true,show ¬n = 0#u64 from by scalar_tac,
    show n < capacity from by scalar_tac,reconstruct,core.result.Result.Insts.CoreOpsTry.branch,
    field_array_ne3 expected root different]

theorem append_validation_cases3 (n : U64) (root : Digest12) (f : Frontier12) (empty : EmptyRoots12)
    (positive : 0 < n.val) (bound : n.val < 2^20) (fc : CanonicalNodes12 f) (ec : CanonicalNodes12 empty)
    (shape : FrontierShape12 n f empty) :
    ∃ expected : Digest12,
      IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level ⟨n,root,f⟩ empty (0#usize) = .ok (.Ok expected) ∧
      CanonicalWords11 expected ∧
      (expected = root → IncrementalMerkleTreeV1.validate_with_empty_roots ⟨n,root,f⟩ empty = .ok (.Ok ())) ∧
      (expected ≠ root → IncrementalMerkleTreeV1.validate_with_empty_roots ⟨n,root,f⟩ empty = .ok (.Err PoolV1TreeError.RootMismatch)) := by
  obtain ⟨_,success,expected,rfl,canonical⟩ := spec_result (reconstruct3 ⟨n,root,f⟩ empty (0#usize) bound (by scalar_tac) fc ec)
  refine ⟨expected,success,canonical,?_,?_⟩
  · intro same
    subst expected
    exact validate_reconstructed3 n root f empty positive bound shape success
  · intro different
    exact validate_other_root3 n root expected f empty positive bound shape success different

#print axioms validate_other_root3
#print axioms append_validation_cases3
end AspisRefine.PoolHash3
end
