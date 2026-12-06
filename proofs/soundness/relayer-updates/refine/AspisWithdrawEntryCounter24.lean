import AspisWithdrawCounter24
import contracts.CoreOptionResultCombinators_poolThenSomeUsize24
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem account_counter24 (pool master : solana_pubkey.Pubkey)
    (info : solana_account_info.AccountInfo) (id : U8) (lane : Lane12)
    (cells : PoolCellBytes) (physical : PhysicalAccountState)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : cells info.data = (physical info.key).copied_data.deref)
    (success : pair_forest.decode_lane_account_from_program_invariant_v1 pool master id info true = .ok (.Ok lane)) :
    lane.tree.next_leaf_index.val = littleEndian1 (((physical info.key).copied_data.deref.val.drop 88).take 8) := by
  unfold pair_forest.decode_lane_account_from_program_invariant_v1 at success
  accepted_steps success
  all_goals repeat' (source_option10 success <;> accepted_steps success)
  all_goals
    have count := invariant_counter24 _ _ _ _ lane success
    have read := carried info _ _ _ (by assumption) (by assumption)
    rw [read,entry] at count
    exact count

theorem loaded_counter24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (cells : PoolCellBytes) (root : Execution21)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells (Entry18 a) root)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs)) :
    inputs.lane.tree.next_leaf_index.val =
      littleEndian1 (((root.pre (a 2).key).copied_data.deref.val.drop 88).take 8) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at2 : Slice.index_usize (Entry18 a) 2#usize = .ok (a 2) := by simp [Entry18,Slice.index_usize]
  have laneCounter : ∀ id lane (x : core.result.Result Lane12 solana_program_error.ProgramError),
      pair_forest.decode_terminal_lane_box_v1 pool (a 0).key id (a 2) = .ok x →
      core.result.Result.Insts.CoreOpsTry.branch x = .ok (core.ops.control_flow.ControlFlow.Continue lane) →
      lane.tree.next_leaf_index.val = littleEndian1 (((root.pre (a 2).key).copied_data.deref.val.drop 88).take 8) := by
    intro id lane x observed hb
    cases x with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at hb
    | Ok v =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at hb
      have e := core.ops.control_flow.ControlFlow.Continue.inj (Result.ok_injective hb)
      subst e
      unfold pair_forest.decode_terminal_lane_box_v1 at observed
      obtain ⟨r,hr,h1⟩ := bind_ok_inv _ _ _ observed
      cases r with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at h1
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h1
        have same := core.result.Result.Ok.inj (Result.ok_injective h1)
        subst same
        exact account_counter24 pool (a 0).key (a 2) id _ cells root.pre carried (entry _ _ at2) hr
  unfold pair_forest.load_terminal_inputs_v1 at success
  simp only [at0,at2,bind_ok] at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    apply laneCounter _ _ _ (by assumption)
    first | assumption | (unfold core.result.Result.Insts.CoreOpsTry.branch; assumption)

#print axioms account_counter24
#print axioms loaded_counter24
end AspisRefine.BorrowFix24
end
