import AspisWithdrawDepth24
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem handler_stages24
    (pool : solana_pubkey.Pubkey) (a : Fin 17 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) data slot rent runtime =
      .ok (.Ok (),runtimeOut)) :
    ∃ inputs layout marker withdrawal created runtime1 verified,
    pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs) ∧
    pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (layout,marker,withdrawal,created),runtime1) ∧
    pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry18 a) inputs layout slot () = .ok (.Ok verified,()) ∧
    pair_forest.settle_terminal_withdrawal_v1 solana runtime1 (Entry18 a) (a 0) layout.token_start withdrawal =
      .ok (.Ok (),runtimeOut) ∧
    pair_forest.write_terminal_accounts_v1 (Entry18 a) layout inputs.lane verified marker.encoded_marker created =
      .ok (.Ok ()) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.process_pair_forest_terminal_v1 at success
  obtain ⟨⟨result,run,hostValue⟩,call,done⟩ := bind_ok_inv _ _ _ success
  have equal := Result.ok_injective done
  have resultEq := congrArg Prod.fst equal
  have runtimeEq := congrArg Prod.snd equal
  dsimp only at resultEq
  subst result
  rw [Subsingleton.elim run runtimeOut] at call
  cases hostValue
  unfold pair_forest.process_pair_forest_terminal_with_host_v1 at call
  simp only [at0,bind_ok,nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker] at call
  have success := call
  accepted_steps success
  all_goals
    have he := Result.ok_injective success
    try casesm* Unit
    exact ⟨_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,by assumption⟩

#print axioms handler_stages24
end AspisRefine.BorrowFix24
end
