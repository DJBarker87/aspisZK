import AspisPoolRootWritePhysical

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Accepted token parses require exactly 165 bytes, on the whole emitted
domain. This includes no assumption about an account's owner. -/
theorem token_parse_length (bytes : Slice U8) (token : vault.LegacyTokenAccountV1)
    (h : vault.parse_legacy_token_account_v1 bytes = .ok (.Ok token)) :
    bytes.val.length = 165 := by
  unfold vault.parse_legacy_token_account_v1 at h
  source_head h
  split at h
  · obtain ⟨e,he,h⟩ := bind_ok_inv _ _ _ h
    simp at h
  · rename_i hn
    simpa [vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES] using hn

theorem physicalWorld_non_token (before : PhysicalAccountState) (key : solana_pubkey.Pubkey)
    (h : (before key).copied_data.deref.val.length ≠ 165) :
    physicalWorld before key = none := by
  classical
  have hn : ¬ ∃ token, vault.parse_legacy_token_account_v1
      (before key).copied_data.deref = .ok (.Ok token) := by
    rintro ⟨token,ht⟩
    exact h (token_parse_length _ token ht)
  simp only [physicalWorld,worldOfData,dite_eq_right hn]

/-- A checked write to a non-token-sized account preserves the entire World,
including the written address. Other addresses use the physical frame. -/
theorem checked_write_world
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState) (len : Usize)
    (hlen : len.val = (before account.key).copied_data.deref.val.length)
    (nonToken : len.val ≠ 165)
    (fit : pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true)
    (h : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    physicalWorld (post account start stop bytes before) = physicalWorld before := by
  obtain ⟨hl,hf⟩ := checked_write_physical post boundary account start stop bytes before len hlen fit h
  funext key
  by_cases hk : key = account.key
  · subst key
    have hn : (before account.key).copied_data.deref.val.length ≠ 165 := by
      rwa [← hlen]
    rw [physicalWorld_non_token _ _ (by rwa [hl]),physicalWorld_non_token _ _ hn]
  · exact (hf key hk).2

/-- Root-page writes, including both append boundaries, preserve the World
when the checked page length is not a token-account length. -/
theorem root_page_world
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (write : pair_forest.RootPageWriteV1)
    (before : PhysicalAccountState) (len : Usize)
    (hlen : len.val = (before account.key).copied_data.deref.val.length)
    (nonToken : len.val ≠ 165)
    (fit : pair_forest.root_page_write_fits_v1 write len = .ok true)
    (h : pair_forest.write_root_page_v1 account write = .ok (.Ok ())) :
    physicalWorld (rootPagePost post account write before) = physicalWorld before := by
  obtain ⟨hl,hf⟩ := root_page_physical post boundary account write before len hlen fit h
  funext key
  by_cases hk : key = account.key
  · subst key
    have hn : (before account.key).copied_data.deref.val.length ≠ 165 := by rwa [← hlen]
    rw [physicalWorld_non_token _ _ (by rwa [hl]),physicalWorld_non_token _ _ hn]
  · apply worldOfData_at_eq
    exact congrArg (fun a => a.copied_data.deref) (hf key hk)

#print axioms token_parse_length
#print axioms physicalWorld_non_token
#print axioms checked_write_world
#print axioms root_page_world
end AspisRefine.Pool
