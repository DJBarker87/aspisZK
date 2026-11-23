import AspisWithdrawBase60

/-! Round 60. The one check of the withdrawal that bounds the checkpoint sequence: the nullifier marker (`validate_pool_v1_nullifier_marker`) rejects a retained anchor sequence above the leaf capacity 1048576
(`InvalidAnchorSequence`). The checkpoint instruction itself does not bound `next_checkpoint_sequence` by that capacity (it only requires the checked successor to exist), so a checkpoint stored at a sequence above the capacity
cannot be withdrawn against. `marker_rejects_large_seq60` is the compiled statement of the failing check; `marker_valid60` (AspisWithdrawBase60.lean) needs `seqB`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix60
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix21 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix53
attribute [local instance] Classical.propDecidable

theorem marker_rejects_large_seq60 (seq : U64) (big : 1048576 < seq.val) (g n : Digest12)
    (master deployment profile release : Array U8 32#usize)
    (nonzero : ∀ b ∈ [master,deployment,profile,release], NonzeroBytes18 b) :
    aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker
      (MarkerPlain60 seq g n master deployment profile release) =
      .ok (.Err aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerFormatError.InvalidAnchorSequence) := by
  obtain ⟨cap,capOk,capVal⟩ := AspisRefine.PoolHash1.spec_result capacity3
  have capEq : cap = 1048576#u64 := by apply UScalar.eq_of_val_eq; exact capVal
  rw [capEq] at capOk
  have nz (b) (mem : b ∈ [master,deployment,profile,release]) := nonzero b mem
  have gt : (1048576#u64) < seq := by
    rw [UScalar.lt_equiv]; simpa using big
  simp only [aspis_statement.pool_v1.nullifier_marker.validate_pool_v1_nullifier_marker,MarkerPlain60,
    nonzero_compare3 master (nz master (by simp)),nonzero_compare3 deployment (nz deployment (by simp)),
    nonzero_compare3 profile (nz profile (by simp)),nonzero_compare3 release (nz release (by simp)),
    capOk,bind_ok,Bool.false_eq_true,ite_false]
  simp [gt]

#print axioms marker_rejects_large_seq60
end AspisRefine.BorrowFix60
end
