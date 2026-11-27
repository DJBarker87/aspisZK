import contracts.RuntimeFaithful31
import AspisPoolMarkerCreationCalls
import contracts.SdkTypeModels_poolPubkeyEq
import AspisPoolWriteRanges
import contracts.S2TrustedSdkBorrow_poolTryBorrowDataBytes

/-! Local marker size facts. RuntimeFaithful31 remains an explicit,
unadopted endpoint hypothesis. -/
noncomputable section
namespace AspisRefine.State.MarkerSize32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment
open AspisRefine.Pool.Combined30 AspisRefine.Pool.Faithful31

/-- The source's populated-copy recheck establishes both fields, rather than
merely the lower bound needed for a prefix write. -/
theorem populated_copy
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (copy : account_write.AccountCopyV1)
    (h : nullifier.recheck_pair_forest_nullifier_marker_copy_v1 program account copy =
      .ok (.Ok .PopulateProgramOwnedZeroed)) :
    copy.copied_owner = program ∧ copy.copied_data.deref.val.length = 208 := by
  have len := populate_marker_copy_length program account copy h
  constructor
  · unfold nullifier.recheck_pair_forest_nullifier_marker_copy_v1 at h
    rw [eqRow] at h
    accepted_steps h
    all_goals simp_all
  · have n := congrArg UScalar.val len
    simpa [alloc.vec.Vec.len,alloc.vec.Vec.deref,Slice.len,
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES] using n

/-- Existing-marker source recheck reads exactly 208 bytes and observes the
Pool owner in AccountInfo. Physical owner reconstruction is separate. -/
theorem populated_account
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (h : nullifier.classify_nullifier_marker_account_v1 program account =
      .ok (.Ok .PopulateProgramOwnedZeroed)) :
    account.owner = program ∧ (before account.key).copied_data.deref.val.length = 208 := by
  unfold nullifier.classify_nullifier_marker_account_v1 at h
  rw [eqRow] at h
  accepted_steps h
  all_goals
    first
    | (solve | exfalso; simp_all)
    | (constructor
       · simp_all
       · have bytes := borrow account _ _ _ (by assumption) (by assumption)
         dsimp only at bytes
         rw [← bytes]
         simp_all [Slice.len,aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES])

/-- Checked WRITE preserves owner and exact length at every address, including
aliases of the written account. No whole-handler assertion is a premise. -/
theorem write_fields
    (post : WriteDataPostState)
    (row : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState)
    (hs : start.val ≤ stop.val) (hz : stop.val - start.val = bytes.val.length)
    (he : stop.val ≤ (before account.key).copied_data.deref.val.length)
    (success : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    ∀ key, (post account start stop bytes before key).copied_owner = (before key).copied_owner ∧
      (post account start stop bytes before key).copied_data.deref.val.length =
        (before key).copied_data.deref.val.length := by
  intro key
  refine ⟨?_,write_data_lengths post row account start stop bytes before hs hz he success key⟩
  by_cases hk : key = account.key
  · subst key
    exact (row account start stop bytes before hs hz he success).1
  · rw [(row account start stop bytes before hs hz he success).2.2.2 key hk]

#print axioms populated_account
#print axioms populated_copy
#print axioms write_fields
end AspisRefine.State.MarkerSize32
end
