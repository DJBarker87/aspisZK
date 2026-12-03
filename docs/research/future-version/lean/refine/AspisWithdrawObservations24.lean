import AspisWithdrawReturn24
import AspisWithdrawValues24
import AspisWithdrawLayer1Statement22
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

variable (pool : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
  (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
  (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
  (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
  (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
  (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
  (append : history.RootPageAppendOneV1)

theorem invoke_at_source24
    (source : SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append) :
    pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
      pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
      dispatch (a 10) (a 0) (a 1) (a 2) (Registry18 a) (a 9) (VerifierCheckpoint18 a) () =
        .ok (.Ok verified.authenticated,()) := by
  obtain ⟨other,planned,invoked⟩ := verify_dispatch24 pool a inputs header slot verified source.2.2.2.2.1
  have same := core.result.Result.Ok.inj (Result.ok_injective (planned.symm.trans source.2.2.2.1))
  subst other
  exact invoked

theorem writes_at_source24
    (source : SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append)
    (handler : pair_forest.process_pair_forest_terminal_v1 solana pool (Entry18 a) data slot rent runtime = .ok (.Ok (),runtimeOut)) :
    pair_forest.write_terminal_accounts_v1 (Entry18 a) (Layout18 header) inputs.lane verified marker.encoded_marker none = .ok (.Ok ()) := by
  obtain ⟨otherInputs,layout,otherMarker,withdrawal,feePlan,created,runtime1,runtime2,otherVerified,loaded,prepared,verifiedOk,settled,feeSettled,writes⟩ :=
    handler_stages24 pool a data slot rent runtime runtimeOut handler
  have inputsEq := core.result.Result.Ok.inj (Result.ok_injective (loaded.symm.trans source.1))
  subst otherInputs
  have prepEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (prepared.symm.trans source.2.1)))
  have layoutEq := congrArg Prod.fst prepEq
  have markerEq := congrArg (fun x => x.2.1) prepEq
  have createdEq := congrArg (fun x => x.2.2.2.2) prepEq
  dsimp only at layoutEq markerEq createdEq
  rw [layoutEq] at verifiedOk writes
  rw [markerEq,createdEq] at writes
  have verifiedEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (verifiedOk.symm.trans source.2.2.2.2.1)))
  try dsimp only at verifiedEq
  rw [verifiedEq] at writes
  exact writes

theorem source_plan_unique24
    {otherInputs : pair_forest.TerminalInputsV1} {otherHeader : history.RootPageHeaderV1}
    {otherMarker : nullifier.PlannedPairForestNullifierMarkerV1} {otherPlan : vault.LegacyWithdrawalTransferPlanV1}
    {otherVerified : pair_forest.TerminalVerifiedV1} {otherDispatch : pair_forest_dispatch.PlannedPairForestDispatchV1}
    {otherAppend : history.RootPageAppendOneV1}
    (left : SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append)
    (right : SourceSites18 pool a data slot rent runtime runtimeOut otherInputs otherHeader otherMarker otherPlan otherVerified otherDispatch otherAppend) :
    inputs = otherInputs ∧ plan = otherPlan := by
  have inputsEq := core.result.Result.Ok.inj (Result.ok_injective (left.1.symm.trans right.1))
  subst otherInputs
  have prepEq := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (left.2.1.symm.trans right.2.1)))
  have planEq := congrArg (fun x => x.2.2.1) prepEq
  dsimp only at planEq
  exact ⟨rfl,pair_forest.TerminalWithdrawalPlanV1.Spl.inj (Option.some.inj planEq)⟩

#print axioms source_plan_unique24

#print axioms invoke_at_source24
#print axioms writes_at_source24
end AspisRefine.BorrowFix24
end
