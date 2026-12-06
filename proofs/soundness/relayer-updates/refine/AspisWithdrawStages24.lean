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
    (pool : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) data slot rent runtime =
      .ok (.Ok (),runtimeOut)) :
    ∃ inputs layout marker withdrawal feePlan created runtime1 runtime2 verified,
    pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs) ∧
    pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (layout,marker,withdrawal,feePlan,created),runtime1) ∧
    pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry18 a) inputs layout slot () = .ok (.Ok verified,()) ∧
    pair_forest.settle_terminal_withdrawal_v1 solana runtime1 (Entry18 a) (a 0) layout.token_start withdrawal =
      .ok (.Ok (),runtime2) ∧
    (match feePlan with
     | none => runtime2 = runtimeOut
     | some p => pair_forest.settle_terminal_fee_v1 solana runtime2 (Entry18 a) (a 0) layout.token_start
         inputs.withdrawal p = .ok (.Ok (),runtimeOut)) ∧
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
  obtain ⟨inputs,layout,marker,withdrawal,feePlan,created,runtime1,runtime2,host1,verified,master,markerImage,
    loaded,prepared,verifiedOk,masterAt,settled,fee,encoded,writes⟩ :=
    AspisRefine.Pool.terminal_fee_stage solana
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      pool (Entry18 a) data slot rent runtime runtimeOut () () call
  have hm : master = a 0 := Result.ok_injective (masterAt.symm.trans at0)
  subst hm
  cases host1
  have enc : marker.encoded_marker = markerImage := by
    have h := encoded
    simp only [nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker] at h
    exact Result.ok_injective h
  rw [← enc] at writes
  exact ⟨inputs,layout,marker,withdrawal,feePlan,created,runtime1,runtime2,verified,loaded,prepared,verifiedOk,
    settled,fee,writes⟩

#print axioms handler_stages24
end AspisRefine.BorrowFix24
end
