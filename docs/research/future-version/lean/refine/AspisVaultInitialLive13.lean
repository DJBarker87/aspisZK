import AspisVaultRootSequence13

noncomputable section
namespace AspisRefine.Pool.VaultConfig.Sequence13
open Aeneas Aeneas.Std AspisX2 Split11

/-- The initial live byte is obtained from the actual parser check, not an
additional assumption about the physical initial copy. -/
theorem initial_live13 (token mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (h : Initial11 token mint pda initial) : Live11 initial := by
  obtain ⟨_,_,parsed,parse,_,_,_⟩ := h
  unfold vault.parse_legacy_token_account_v1 at parse
  accepted_steps parse
  all_goals
    apply Or.inl
    have checked : ∃ x : U8,
        Slice.index_usize initial.copied_data.deref vault.TOKEN_ACCOUNT_STATE_OFFSET = .ok x ∧
        ¬ (x != vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED) = true := by
      exact ⟨_,by assumption,by assumption⟩
    obtain ⟨x,index,ne⟩ := checked
    have eq : x = vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED := by
      simpa only [bne_iff_ne,not_not] using ne
    rw [eq] at index
    simp only [Slice.index_usize,vault.TOKEN_ACCOUNT_STATE_OFFSET,
      vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED] at index
    cases lookup : initial.copied_data.deref.val[108]? with
    | none => simp [lookup] at index
    | some value =>
      simp [lookup] at index
      simpa [stateByte11,List.head?_drop,lookup] using index

#print axioms initial_live13
end AspisRefine.Pool.VaultConfig.Sequence13
end
