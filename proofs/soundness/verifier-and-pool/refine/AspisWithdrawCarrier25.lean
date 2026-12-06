import AspisWithdrawPreparationFrontier20
import AspisDepositVault16

/-! Delivery carrier, modelled as the Rust does it. `pair_forest.require_delivery_carrier_v1` is a
check on the instructions-sysvar account of the prepared layout (index 17 of the 18-account list).
It rejects (a) a key different from the instructions sysvar id, (b) a writable account, (c) a signer,
(d) a failed data borrow, and (e) a data image on which `check_delivery_carrier_bytes_v1` does not
accept the program id, the transition flag and the delivery digest. Nothing here assumes the check away:
`carrier_at_prepare25` extracts its success from the accepted `prepare_terminal_marker_v1`, and
`carrier_guards25` extracts the three account-level rejection paths a success rules out.
The byte-level acceptance (e) is left as the exact success equation of the emitted function. -/

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- An accepted marker preparation contains an accepted carrier check on account 17. -/
theorem carrier_at_prepare25 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (header : history.RootPageHeaderV1) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (prepared : pair_forest.PairForestSpendLayoutV1 × nullifier.PlannedPairForestNullifierMarkerV1 ×
      Option pair_forest.TerminalWithdrawalPlanV1 × Option pair_forest.TerminalWithdrawalPlanV1 × Option Usize)
    (is_native : Bool)
    (nat : vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native)
    (layout : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints =
      .ok (.Ok (Layout18 header)))
    (success : pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok prepared,runtimeOut)) :
    pair_forest.require_delivery_carrier_v1 pool (a 17) inputs.request = .ok (.Ok ()) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at5 : Slice.index_usize (Entry18 a) 5#usize = .ok (a 5) := by simp [Entry18,Slice.index_usize]
  have at6 : Slice.index_usize (Entry18 a) 6#usize = .ok (a 6) := by simp [Entry18,Slice.index_usize]
  have at17 : Slice.index_usize (Entry18 a) 17#usize = .ok (a 17) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.prepare_terminal_marker_v1 at success
  simp only [at0,nat,layout,Layout18,at5,at6,at17,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at success
  obtain ⟨r1,hr1,h1⟩ := bind_ok_inv _ _ _ success
  cases r1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h1
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h1
    obtain ⟨r2,hr2,h2⟩ := bind_ok_inv _ _ _ h1
    cases r2 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h2
    | Ok u => cases u; exact hr2

/-- The three account-level rejection paths of the carrier check are ruled out by its success. -/
theorem carrier_guards25 (row : AspisContracts.SdkTypeModels.poolPubkeyEq) (pool : solana_pubkey.Pubkey) (sysvar : solana_account_info.AccountInfo)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (success : pair_forest.require_delivery_carrier_v1 pool sysvar request = .ok (.Ok ())) :
    ∃ id, solana_sdk_ids.sysvar.instructions.ID = .ok id ∧ sysvar.key = id ∧
      sysvar.is_writable = false ∧ sysvar.is_signer = false := by
  unfold pair_forest.require_delivery_carrier_v1 at success
  obtain ⟨p,hp,h1⟩ := bind_ok_inv _ _ _ success
  obtain ⟨b,hb,h2⟩ := bind_ok_inv _ _ _ h1
  have errNe : ∀ (pe : solana_program_error.ProgramError),
      (Result.ok (core.result.Result.Err pe) : Result (core.result.Result Unit solana_program_error.ProgramError)) ≠
        Result.ok (core.result.Result.Ok ()) := by
    intro pe h; have := Result.ok_injective h; cases this
  by_cases hb' : b = true
  · rw [if_pos hb'] at h2
    obtain ⟨pe,_,h3⟩ := bind_ok_inv _ _ _ h2
    exact absurd h3 (errNe pe)
  · have bfalse : b = false := by simpa using hb'
    subst bfalse
    have keyEq : sysvar.key = p := AspisRefine.BorrowFix16.ne_false16' row hb (by simp)
    by_cases w : sysvar.is_writable = true
    · rw [if_pos w] at h2
      obtain ⟨pe,_,h3⟩ := bind_ok_inv _ _ _ h2
      exact absurd h3 (errNe pe)
    · rw [if_neg w] at h2
      by_cases sg : sysvar.is_signer = true
      · rw [if_pos sg] at h2
        obtain ⟨pe,_,h3⟩ := bind_ok_inv _ _ _ h2
        exact absurd h3 (errNe pe)
      · exact ⟨p,hp,keyEq,by simpa using w,by simpa using sg⟩

#print axioms carrier_at_prepare25
#print axioms carrier_guards25
end AspisRefine.BorrowFix20
end
