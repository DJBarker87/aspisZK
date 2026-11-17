import AspisStatePayerBoundary8
import AspisStateHandlerLogs5
import AspisPoolWithdrawalAccounts
import AspisPoolWithdrawalInfos
import AspisPoolInstructionFrame
import AspisPoolRangeAccountKeys

/-! Status: target not yet established. Source-derived token account extraction.
EntryOwner8 and RuntimeAtomic6 remain named UNADOPTED hypotheses, unused here.
No writable-disjointness or preservation premise is introduced. -/
noncomputable section
namespace AspisRefine.State.Fold9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.Pool.Logged28 AspisRefine.Pool.Combined30

/-- Actual successful borrow, dereference and legacy-token parse. -/
def ReadToken9 (account : solana_account_info.AccountInfo) : Prop :=
  ∃ guard release bytes token,
    solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok guard,release) ∧
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes ∧
    vault.parse_legacy_token_account_v1 bytes = .ok (.Ok token)

theorem parsed_token_branch9 (bytes : Slice U8)
    (result : core.result.Result vault.LegacyTokenAccountV1 solana_program_error.ProgramError)
    (token : vault.LegacyTokenAccountV1)
    (parsed : vault.parse_legacy_token_account_v1 bytes = .ok result)
    (branch : core.result.Result.Insts.CoreOpsTry.branch result =
      .ok (core.ops.control_flow.ControlFlow.Continue token)) :
    vault.parse_legacy_token_account_v1 bytes = .ok (.Ok token) := by
  cases result with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
  | Ok t =>
    have he : t = token := by simpa [core.result.Result.Insts.CoreOpsTry.branch] using branch
    simpa only [he] using parsed

theorem read_token_not_marker9 (state : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (read : ReadToken9 account) : ¬ Fold8.ExistingMarker8 program state account.key := by
  obtain ⟨guard,release,bytes,token,hb,hd,hp⟩ := read
  exact Fold8.borrowed_token_excludes_marker8 state borrow program account guard release bytes token hb hd hp

theorem deposit_five_values9 (accounts : Slice solana_account_info.AccountInfo)
    (five : Array solana_account_info.AccountInfo 5#usize) (back)
    (h : vault.exact_five_accounts accounts = .ok (.Ok five,back)) :
    ∃ m s a v t,
      Slice.index_usize accounts 0#usize = .ok m ∧
      Slice.index_usize accounts 1#usize = .ok s ∧
      Slice.index_usize accounts 2#usize = .ok a ∧
      Slice.index_usize accounts 3#usize = .ok v ∧
      Slice.index_usize accounts 4#usize = .ok t ∧
      five = Array.make 5#usize [m,s,a,v,t] := by
  unfold vault.exact_five_accounts at h
  accepted_steps h
  all_goals
    have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
    cases he
    exact ⟨_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,by assumption,rfl⟩

/-- Deposit's writable accounts are precisely relative positions 1 and 3.
The successful parses are of those same AccountInfos, before the transfer. -/
theorem deposit_plan_tokens9
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (program pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyDepositTransferPlanV1)
    (h : vault.plan_legacy_deposit_transfer_from_identity_v1 program pool identity accounts amount = .ok (.Ok p)) :
    ∃ source vaultAccount,
      Slice.index_usize accounts 1#usize = .ok source ∧
      Slice.index_usize accounts 3#usize = .ok vaultAccount ∧
      ReadToken9 source ∧ ReadToken9 vaultAccount ∧
      (∀ key, instructionWritable p.instruction key ↔ key = source.key ∨ key = vaultAccount.key) := by
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1 at h
  obtain ⟨⟨res,back⟩,hf,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  cases res with
  | Err e => simp at h
  | Ok five =>
    obtain ⟨m,s,a,v,t,hm,hs,ha,hv,ht,he⟩ := deposit_five_values9 accounts five back hf
    subst five
    simp [Array.index_usize,Array.make] at h
    simp only [metas.1,metas.2,Aeneas.Std.lift,bind_ok] at h
    accepted_steps h
    all_goals try (split at h <;> accepted_steps h)
    all_goals try (split at h <;> accepted_steps h)
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      cases he
      refine ⟨s,v,hs,hv,?_,?_,?_⟩
      · exact ⟨_,_,_,_,by assumption,by assumption,parsed_token_branch9 _ _ _ (by assumption) (by assumption)⟩
      · exact ⟨_,_,_,_,by assumption,by assumption,parsed_token_branch9 _ _ _ (by assumption) (by assumption)⟩
      · intro key
        simp [instructionWritable,alloc.slice.Slice.into_vec,Array.to_slice,Array.make]
        constructor <;> rintro (hs | hv)
        · exact Or.inl hs.symm
        · exact Or.inr hv.symm
        · exact Or.inl hs.symm
        · exact Or.inr hv.symm

/-- Withdrawal's writable accounts are precisely relative positions 1 and 2,
and the token parses are tied to those exact input positions. -/
theorem withdrawal_plan_tokens9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (program pool destination : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (hints : Option vault.VaultBumpHintsV1) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity accounts destination amount hints = .ok (.Ok p)) :
    ∃ vaultAccount destAccount,
      Slice.index_usize accounts 1#usize = .ok vaultAccount ∧
      Slice.index_usize accounts 2#usize = .ok destAccount ∧
      ReadToken9 vaultAccount ∧ ReadToken9 destAccount ∧
      (∀ key, instructionWritable p.instruction key ↔ key = vaultAccount.key ∨ key = destAccount.key) := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at h
  obtain ⟨⟨res,back⟩,hf,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  cases res with
  | Err e => simp at h
  | Ok five =>
    obtain ⟨m,v,d,a,t,hm,hv,hd,ha,ht,he,_⟩ := withdrawal_five_values eqRow accounts five back hf
    subst five
    simp [Array.index_usize,Array.make] at h
    accepted_steps h
    all_goals
      have values := checked_plan_values _ _ _ _ _ _ _ _ _ _ h
      have writable := checked_plan_writable metas _ _ _ _ _ _ _ _ _ _ h
      refine ⟨v,d,hv,hd,?_,?_,?_⟩
      · exact ⟨_,_,_,_,by assumption,by assumption,parsed_token_branch9 _ _ _ (by assumption) (by assumption)⟩
      · exact ⟨_,_,_,_,by assumption,by assumption,parsed_token_branch9 _ _ _ (by assumption) (by assumption)⟩
      · intro key
        rw [writable,values.2.1,values.2.2.1]

/-- The accepted deposit plan derives the marker exclusion; no writable set
or disjointness condition is assumed. -/
theorem deposit_plan_marker_frame9
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (state : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyDepositTransferPlanV1)
    (h : vault.plan_legacy_deposit_transfer_from_identity_v1 program pool identity accounts amount = .ok (.Ok p)) :
    ∀ key, Fold8.ExistingMarker8 program state key → ¬ instructionWritable p.instruction key := by
  obtain ⟨s,v,_,_,rs,rv,hw⟩ := deposit_plan_tokens9 metas program pool identity accounts amount p h
  intro key marker writable
  rcases (hw key).mp writable with same | same
  · subst key; exact read_token_not_marker9 state borrow program s rs marker
  · subst key; exact read_token_not_marker9 state borrow program v rv marker

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @deposit_plan_tokens9
#check @withdrawal_plan_tokens9
#check @deposit_plan_marker_frame9
#print axioms read_token_not_marker9
#print axioms deposit_five_values9
#print axioms deposit_plan_tokens9
#print axioms withdrawal_plan_tokens9
#print axioms deposit_plan_marker_frame9
end AspisRefine.State.Fold9
end
