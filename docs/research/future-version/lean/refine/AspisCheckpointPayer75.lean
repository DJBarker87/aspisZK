import AspisCheckpointTableViews74
import AspisDepositLayer1Statement10

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix75
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10 AspisRefine.BorrowFix74

/-- The payer and System accounts in the checkpoint table pass the source precheck. -/
theorem checkpoint_payer75 (a : Fin 12 → solana_account_info.AccountInfo)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (system nativeLoader : solana_pubkey.Pubkey)
    (signer : (a 10).is_signer = true) (writable : (a 10).is_writable = true)
    (notExecutable : (a 10).executable = false) (payerOwner : (a 10).owner = system)
    (systemKey : (a 11).key = system) (systemOwner : (a 11).owner = nativeLoader)
    (systemExecutable : (a 11).executable = true)
    (systemSigner : (a 11).is_signer = false) (systemWritable : (a 11).is_writable = false)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (nativeId : solana_sdk_ids.native_loader.id = .ok nativeLoader) :
    processor.require_payer_and_system_program (a 10) (a 11) = .ok (.Ok ()) := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  simp [processor.require_payer_and_system_program, signer, writable, notExecutable,
    payerOwner, systemKey, systemOwner, systemExecutable, systemSigner, systemWritable,
    systemId, nativeId, core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
    eqRow, lift, bind_tc_eq]

#print axioms checkpoint_payer75
end AspisRefine.BorrowFix75
end
