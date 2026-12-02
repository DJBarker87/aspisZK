import AspisTerminalFeeV2
import AspisWithdrawLoadRoot20
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

/-- Keep the request split and branch flags of the unchanged load result. -/
theorem load_fields20 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (wire request : Slice U8)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (inputs : pair_forest.TerminalInputsV1)
    (split : pair_forest.split_pair_forest_terminal_bump_hints_v1 wire = .ok (.Ok (request,hints)))
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs)) :
    inputs.hints = hints ∧
    (match inputs.request.public with
     | .Withdrawal _ => inputs.withdrawal = true
     | .PrivateTransfer _ => inputs.withdrawal = false) := by
  unfold pair_forest.load_terminal_inputs_v1 at success
  simp only [split,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    exact ⟨rfl,rfl⟩

/-- The fee flag of the loaded inputs is the fee-amount test on the withdrawal public input. -/
theorem load_fee_flag20 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (wire request : Slice U8)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (inputs : pair_forest.TerminalInputsV1)
    (split : pair_forest.split_pair_forest_terminal_bump_hints_v1 wire = .ok (.Ok (request,hints)))
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs)) :
    (match inputs.request.public with
     | .Withdrawal p => inputs.has_fee = (p.fee_amount != 0#u32)
     | .PrivateTransfer _ => True) := by
  unfold pair_forest.load_terminal_inputs_v1 at success
  simp only [split,bind_ok,core.result.Result.Insts.CoreOpsTry.branch] at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    first
    | exact trivial
    | (have h := ‹pair_forest.terminal_fee_v1 _ = Result.ok _›
       rw [AspisRefine.Pool.FeeV2.terminal_fee_fields] at h
       have e := Result.ok_injective h
       dsimp only at e
       subst e
       rfl)

/-- A wire built from this request image has this exact hint split. -/
theorem split_wire20 (target : HintSplitGoal18) (requestImage : Array U8 388#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (wire : Slice U8)
    (bytes : wire.val = requestImage.val ++
      [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account]) :
    pair_forest.split_pair_forest_terminal_bump_hints_v1 wire = .ok (.Ok (Array.to_slice requestImage,hints)) := by
  obtain ⟨wire',bytes',split⟩ := target requestImage hints
  have equal : wire = wire' := by apply Slice.ext; exact bytes.trans bytes'.symm
  exact equal ▸ split

#print axioms load_fields20
#print axioms split_wire20
end AspisRefine.BorrowFix20
end
