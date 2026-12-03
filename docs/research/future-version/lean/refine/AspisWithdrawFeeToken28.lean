import AspisWithdrawFee27
import AspisWithdrawTokenFields24

/-! Round 8, task 1. The fee transfer's token fields on 19 accounts.

`Fee19 a` is the five-account slice the fee planner builds: mint 11, vault 12, fee payout 16,
authority 14, token program 15 (`terminal_fee_account_indices_v1 11 true`). `fee_plan27` reads
`plan_terminal_fee_v1` on `Entry19` down to `plan_legacy_withdrawal_transfer_from_identity_v1` on
`Fee19`, with the fee amount and payout of the request. `exact_five_fee27` and
`identity_checked_fee27` are `exact_five21` and `identity_checked24` for that slice;
`checked_fields24` (any five keys) then gives the fee plan's TransferChecked from the vault (12)
to the fee payout account (16). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee28
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.Fee27
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable

/-- The fee transfer's five accounts: mint, vault, fee payout, authority, token program. -/
def Fee19 (a : Fin 19 → solana_account_info.AccountInfo) : Slice solana_account_info.AccountInfo :=
  Array.to_slice (Array.make 5#usize [a 11,a 12,a 16,a 14,a 15] (by simp))

theorem fee_plan27 (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (rent : solana_rent.Rent)
    (raw : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) master request 11#usize hints true false rent =
      .ok (.Ok (.Spl raw))) :
    ∃ (fee : U32) (payoutBytes : Array U8 32#usize) (payout : solana_pubkey.Pubkey)
      (vh : vault.VaultBumpHintsV1),
      pair_forest.terminal_fee_v1 request = .ok (fee,payoutBytes) ∧
      solana_pubkey.Pubkey.new_from_array payoutBytes = .ok payout ∧
      pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault hints = .ok vh ∧
      vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool (a 0).key master.identity
        (Fee19 a) payout fee (some vh) = .ok (.Ok raw) := by
  have b1 : core.convert.num.FromUsizeBool.from true = 1#usize := by rfl
  have w1 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize := usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (11#usize) (4#usize) = 15#usize := usize_add_eq _ _ _ (by decide)
  have w2 : Usize.wrapping_add (11#usize) (2#usize) = 13#usize := usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (11#usize) (3#usize) = 14#usize := usize_add_eq _ _ _ (by decide)
  have v15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have v13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize := usize_add_eq _ _ _ (by decide)
  have v14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize := usize_add_eq _ _ _ (by decide)
  have e11 : Slice.index_usize (Entry19 a) 11#usize = .ok (a 11) := by simp [Entry19,Slice.index_usize]
  have e12 : Slice.index_usize (Entry19 a) 12#usize = .ok (a 12) := by simp [Entry19,Slice.index_usize]
  have e14 : Slice.index_usize (Entry19 a) 14#usize = .ok (a 14) := by simp [Entry19,Slice.index_usize]
  have e15 : Slice.index_usize (Entry19 a) 15#usize = .ok (a 15) := by simp [Entry19,Slice.index_usize]
  have e16 : Slice.index_usize (Entry19 a) 16#usize = .ok (a 16) := by simp [Entry19,Slice.index_usize]
  unfold pair_forest.plan_terminal_fee_v1 at h
  obtain ⟨⟨fee,payoutBytes⟩,hfv,h⟩ := bind_ok_inv _ _ _ h
  unfold pair_forest.terminal_fee_account_indices_v1 at h
  simp only [Bool.false_eq_true, ite_false, Aeneas.Std.lift, bind_ok, b1, w1, w4, w2, w3, v15, v13, v14] at h
  obtain ⟨i0,i1,i2,i3,i4⟩ := AspisRefine.State.MarkerFold33.FeeV3.idx5 (11#usize) (12#usize) (16#usize)
    (14#usize) (15#usize)
  rw [i0,i1,i2,i3,i4] at h
  simp only [bind_ok, e11, e12, e14, e15, e16] at h
  obtain ⟨⟨c1,d1⟩,hc1,h2⟩ := bind_ok_inv _ _ _ h
  obtain ⟨⟨c3,d3⟩,hc3,h4⟩ := bind_ok_inv _ _ _ h2
  obtain ⟨⟨c5,d5⟩,hc5,h6⟩ := bind_ok_inv _ _ _ h4
  obtain ⟨⟨c7,d7⟩,hc7,h8⟩ := bind_ok_inv _ _ _ h6
  obtain ⟨⟨c9,d9⟩,hc9,h10⟩ := bind_ok_inv _ _ _ h8
  have q1 := clone _ _ _ hc1
  have q3 := clone _ _ _ hc3
  have q5 := clone _ _ _ hc5
  have q7 := clone _ _ _ hc7
  have q9 := clone _ _ _ hc9
  subst q1 q3 q5 q7 q9
  obtain ⟨ai10,hai10,h10'⟩ := bind_ok_inv _ _ _ h10
  have e10 : ai10 = a 15 := Result.ok_injective (hai10.symm.trans
    (AspisRefine.State.MarkerFold33.FeeV3.idx5 (a 11) (a 12) (a 16) (a 14) (a 15)).2.2.2.2)
  subst e10
  obtain ⟨r,hr,h11⟩ := bind_ok_inv _ _ _ h10'
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h11
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h11
    obtain ⟨pk,hpk,h13⟩ := bind_ok_inv _ _ _ h11
    obtain ⟨vb,hvb,h14⟩ := bind_ok_inv _ _ _ h13
    obtain ⟨rp,hrp,h15⟩ := bind_ok_inv _ _ _ h14
    cases rp with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h15
    | Ok p0 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Result.ok.injEq,
        core.result.Result.Ok.injEq, pair_forest.TerminalWithdrawalPlanV1.Spl.injEq] at h15
      subst h15
      exact ⟨fee,payoutBytes,pk,vb,hfv,hpk,hvb,hrp⟩

theorem exact_five_fee27 (a : Fin 19 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq) :
    vault.exact_five_withdrawal_accounts (Fee19 a) =
      .ok (.Ok (Array.make 5#usize [a 11,a 12,a 16,a 14,a 15]),fun _ => ()) := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at row
  simp [vault.exact_five_withdrawal_accounts,Fee19,Array.to_slice,Slice.len,Slice.index_usize,row,
    unique.eq_iff]

theorem identity_checked_fee27 (pool : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (payout : solana_pubkey.Pubkey) (fee : U32) (hints : vault.VaultBumpHintsV1)
    (plan : vault.LegacyWithdrawalTransferPlanV1) (fixed : Fixed10)
    (unique : Function.Injective (fun i => (a i).key))
    (success : vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool (a 0).key identity
      (Fee19 a) payout fee (some hints) = .ok (.Ok plan)) :
    ∃ (vaultAmount payoutAmount : U64) (decimals bump : U8),
    vault.withdrawal_plan_from_checked_values_v1 (a 11).key (a 12).key (a 16).key (a 14).key
      fee vaultAmount payoutAmount decimals bump = .ok (.Ok plan) ∧
    0 < fee.val ∧
    ∃ empty expectedAuthority,
      vault.withdrawal_vault_authority_v1 pool (a 0).key (a 14).key (a 14).owner (a 14).executable
        (a 14).is_signer (a 14).is_writable empty (some hints) = .ok (.Ok (expectedAuthority,bump)) ∧
      vault.withdrawal_vault_address_ok_v1 pool (a 0).key (a 12).key (some hints) = .ok true := by
  unfold vault.plan_legacy_withdrawal_transfer_from_identity_v1 at success
  rw [exact_five_fee27 a unique fixed.1] at success
  simp only [bind_ok,uncurry_apply_pair] at success
  simp [Array.index_usize,Array.make] at success
  accepted_steps success
  all_goals
    refine ⟨_,_,_,_,success,?_,_,_,by assumption,?_⟩
    swap
    · first
      | assumption
      | (rw [‹vault.withdrawal_vault_address_ok_v1 pool (a 0).key (a 12).key (some hints) = Result.ok _›]
         congr 1 <;> assumption)
    have nonzero : fee ≠ 0#u32 := by assumption
    by_contra bad
    apply nonzero
    apply UScalar.eq_of_val_eq
    have : fee.val = 0 := by omega
    simpa using this

/-- The fee plan's transfer: Token program, from the vault (12) to the fee payout account (16),
signed by the vault authority (14), amount = fee x unit. -/
theorem fee_transfer27 (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (pool token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (rent : solana_rent.Rent)
    (raw : vault.LegacyWithdrawalTransferPlanV1)
    (fixed : Fixed10) (unique : Function.Injective (fun i => (a i).key))
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (h : pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0) master request 11#usize hints true false rent =
      .ok (.Ok (.Spl raw))) :
    ∃ (fee : U32) (payoutBytes : Array U8 32#usize),
      pair_forest.terminal_fee_v1 request = .ok (fee,payoutBytes) ∧ 0 < fee.val ∧
      raw.instruction.program_id = token ∧ raw.vault = (a 12).key ∧ raw.mint = (a 11).key ∧
      raw.destination = (a 16).key ∧ raw.authority = (a 14).key ∧
      (∃ unit : U64, vault.value_unit_from_decimals raw.decimals = .ok (.Ok unit) ∧
        raw.amount.val = fee.val * unit.val) ∧
      TransferChecked10 token (a 12).key (a 11).key (a 16).key (a 14).key raw.amount raw.decimals =
        .ok raw.instruction := by
  obtain ⟨fee,payoutBytes,payout,vh,hfee,_,_,planned⟩ := fee_plan27 clone pool a master request hints rent raw h
  obtain ⟨va,pa,dec,bump,checked,positive,_⟩ :=
    identity_checked_fee27 pool a master.identity payout fee vh raw fixed unique planned
  obtain ⟨program,vaultEq,mint,dest,auth,amount,_,built⟩ :=
    checked_fields24 token _ _ _ _ fee va pa dec bump raw fixed tokenId checked
  exact ⟨fee,payoutBytes,hfee,positive,program,vaultEq,mint,dest,auth,amount,built⟩

#print axioms fee_plan27
#print axioms exact_five_fee27
#print axioms identity_checked_fee27
#print axioms fee_transfer27
end AspisRefine.Fee28
end
