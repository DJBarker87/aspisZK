import AspisInitialShape51

/-! Round 51, part 3d. The initial vault image is a non-native Initialized legacy image.

`initial_state_one51`: the state byte of `initial` is 1 (Initialized), read from the same parser check as `initial_live13`
(AspisVaultInitialLive13.lean), whose proof is repeated here with the stronger conclusion (`Live11` only says 1 or 2).
`initial_nonNative51`: `NonNative3 token initial`, from it and `initial_shape51`. This removes the named domain fact
`NonNative3 token initial` that the witnesses of rounds 44 to 45 took as a hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix51
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Pool.VaultConfig AspisRefine.Pool.VaultConfig.Split11
open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.BorrowFix48 AspisRefine.Pool.VaultCons

theorem initial_state_one51 (token mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (h : Initial11 token mint pda initial) :
    initial.copied_data.deref.val[108]? = some (1#u8) := by
  obtain ⟨_,_,parsed,parse,_,_,_⟩ := h
  unfold vault.parse_legacy_token_account_v1 at parse
  accepted_steps parse
  all_goals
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
      simp [index]

theorem initial_nonNative51 (token mint pda : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (h : Initial11 token mint pda initial) :
    NonNative3 token initial :=
  (nonNative3_iff48 token initial).2 ⟨shape_of_inv51 token mint pda initial initial h rfl, initial_state_one51 token mint pda initial h⟩

#print axioms initial_state_one51
#print axioms initial_nonNative51
end AspisRefine.BorrowFix51
end
