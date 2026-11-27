import AspisVaultPhysicalSatisfier7
import AspisVaultPhysicalProof7
import AspisVaultPhysicalConclusion7
import AspisVaultPhysicalTeeth7
import AspisVaultPhysicalFlowTeeth7
import AspisVaultPhysicalBoundaryTeeth7
import AspisVaultPhysicalFreshSatisfier7

noncomputable section
namespace AspisRefine.BorrowFix7Audit
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix2 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4 AspisRefine.BorrowFix5
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix7 AspisRefine.BorrowFix7Proof
open AspisRefine.BorrowFix7Fresh
attribute [local instance] Classical.propDecidable

theorem fresh_totals7 (ks : Fin 7 → solana_pubkey.Pubkey) (h : Function.Injective ks)
    (infos : Fin 9 → Slice solana_account_info.AccountInfo) :
    sequenceSum17 (deposits16 (ks 0) (ks 1) (ks 2)) (freshObservations7 ks infos) = 3 ∧
    sequenceSum17 (debits16 (ks 0) (ks 1) (ks 2)) (freshObservations7 ks infos) = 2 := by
  have ne := named_distinct7 ks h
  have prog (n : U8) (src dst : solana_pubkey.Pubkey) :
      (transferN7 n (ks 1) src (ks 5) dst (ks 5)).program_id = ks 1 := rfl
  have contribution (n : U8) (src dst : solana_pubkey.Pubkey) :
      contribution4 (ks 0) (ks 1) (ks 2) (transferN7 n (ks 1) src (ks 5) dst (ks 5),[ks 0]) =
      (if src = dst then (0,0,0) else (if dst = ks 2 then n.val else 0,if src = ks 2 then n.val else 0,0)) := by
    unfold contribution4 decodedFlow4
    rw [transferN_decodes7]
    simp [prog]
  simp [sequenceSum17,freshObservations7,freshRoots7,wrap7,call7,transferCallN7,plainIx6,scopedReceipts16,
    deposits16,debits16,contribution,prog,
    ne 0 1 (by decide),ne 3 2 (by decide),ne 2 3 (by decide),ne 2 4 (by decide),ne 4 2 (by decide)]

#print axioms fresh_totals7
end AspisRefine.BorrowFix7Audit
end

set_option pp.fullNames true
set_option pp.piBinderNames true

#check @AspisRefine.BorrowFix7.transfer_physical7
#print axioms AspisRefine.BorrowFix7.transfer_physical7

#check @AspisRefine.BorrowFix7.quiet_physical7
#print axioms AspisRefine.BorrowFix7.quiet_physical7

#check @AspisRefine.BorrowFix7.named_distinct7
#print axioms AspisRefine.BorrowFix7.named_distinct7

#check @AspisRefine.BorrowFix7.stage_vault7
#print axioms AspisRefine.BorrowFix7.stage_vault7

#check @AspisRefine.BorrowFix7.roots_physical7
#print axioms AspisRefine.BorrowFix7.roots_physical7

#check @AspisRefine.BorrowFix7.joint_premises7
#print axioms AspisRefine.BorrowFix7.joint_premises7

#check @AspisRefine.BorrowFix7.joint_satisfier7
#print axioms AspisRefine.BorrowFix7.joint_satisfier7

#check @AspisRefine.BorrowFix7Proof.data_amount7
#print axioms AspisRefine.BorrowFix7Proof.data_amount7

#check @AspisRefine.BorrowFix7Proof.width_amount7
#print axioms AspisRefine.BorrowFix7Proof.width_amount7

#check @AspisRefine.BorrowFix7Proof.token_ledger7
#print axioms AspisRefine.BorrowFix7Proof.token_ledger7

#check @AspisRefine.BorrowFix7Proof.tree_accounting7
#print axioms AspisRefine.BorrowFix7Proof.tree_accounting7

#check @AspisRefine.BorrowFix7Proof.roots_accounting7
#print axioms AspisRefine.BorrowFix7Proof.roots_accounting7

#check @AspisRefine.BorrowFix7Proof.transaction_accounting7
#print axioms AspisRefine.BorrowFix7Proof.transaction_accounting7

#check @AspisRefine.BorrowFix7Proof.sequence_accounting7
#print axioms AspisRefine.BorrowFix7Proof.sequence_accounting7

#check @AspisRefine.BorrowFix7Proof.layer2_proved7
#print axioms AspisRefine.BorrowFix7Proof.layer2_proved7

#check @AspisRefine.BorrowFix7.joint_conclusion7
#print axioms AspisRefine.BorrowFix7.joint_conclusion7

#check @AspisRefine.BorrowFix7.joint_totals7
#print axioms AspisRefine.BorrowFix7.joint_totals7

#check @AspisRefine.BorrowFix7Teeth.zero_flow_bad7
#print axioms AspisRefine.BorrowFix7Teeth.zero_flow_bad7

#check @AspisRefine.BorrowFix7Teeth.nil_bad7
#print axioms AspisRefine.BorrowFix7Teeth.nil_bad7

#check @AspisRefine.BorrowFix7Teeth.tooth_width7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_width7

#check @AspisRefine.BorrowFix7Teeth.tooth_initial7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_initial7

#check @AspisRefine.BorrowFix7Teeth.tooth_thread7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_thread7

#check @AspisRefine.BorrowFix7Teeth.tooth_entry7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_entry7

#check @AspisRefine.BorrowFix7Teeth.tooth_rootThread7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_rootThread7

#check @AspisRefine.BorrowFix7Teeth.tooth_rollback7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_rollback7

#check @AspisRefine.BorrowFix7Teeth.zero_root_bad7
#print axioms AspisRefine.BorrowFix7Teeth.zero_root_bad7

#check @AspisRefine.BorrowFix7Teeth.root_tooth7
#print axioms AspisRefine.BorrowFix7Teeth.root_tooth7

#check @AspisRefine.BorrowFix7Teeth.tooth_endpoints7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_endpoints7

#check @AspisRefine.BorrowFix7Teeth.tooth_frames7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_frames7

#check @AspisRefine.BorrowFix7Teeth.tooth_nested7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_nested7

#check @AspisRefine.BorrowFix7Teeth.full_implies_except7
#print axioms AspisRefine.BorrowFix7Teeth.full_implies_except7

#check @AspisRefine.BorrowFix7Teeth.no_single_allSuccess7
#print axioms AspisRefine.BorrowFix7Teeth.no_single_allSuccess7

#check @AspisRefine.BorrowFix7Teeth.transfer_contribution7
#print axioms AspisRefine.BorrowFix7Teeth.transfer_contribution7

#check @AspisRefine.BorrowFix7Teeth.single_premises7
#print axioms AspisRefine.BorrowFix7Teeth.single_premises7

#check @AspisRefine.BorrowFix7Teeth.numeric_bad7
#print axioms AspisRefine.BorrowFix7Teeth.numeric_bad7

#check @AspisRefine.BorrowFix7Teeth.withdrawal_except_effect7
#print axioms AspisRefine.BorrowFix7Teeth.withdrawal_except_effect7

#check @AspisRefine.BorrowFix7Teeth.tooth_excess_withdrawal7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_excess_withdrawal7

#check @AspisRefine.BorrowFix7Teeth.tooth_foreign_debit7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_foreign_debit7

#check @AspisRefine.BorrowFix7Teeth.root_except_of_full7
#print axioms AspisRefine.BorrowFix7Teeth.root_except_of_full7

#check @AspisRefine.BorrowFix7Teeth.outgoing_full7
#print axioms AspisRefine.BorrowFix7Teeth.outgoing_full7

#check @AspisRefine.BorrowFix7Teeth.tooth_receipts7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_receipts7

#check @AspisRefine.BorrowFix7Teeth.tooth_positional7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_positional7

#check @AspisRefine.BorrowFix7Teeth.tooth_roots7
#print axioms AspisRefine.BorrowFix7Teeth.tooth_roots7

#check @AspisRefine.BorrowFix7Teeth.committed_failed_child7
#print axioms AspisRefine.BorrowFix7Teeth.committed_failed_child7

#check @AspisRefine.BorrowFix7Teeth.transaction_no_root_success7
#print axioms AspisRefine.BorrowFix7Teeth.transaction_no_root_success7

#check @AspisRefine.BorrowFix7Teeth.sequence_no_root_success7
#print axioms AspisRefine.BorrowFix7Teeth.sequence_no_root_success7

#check @AspisRefine.BorrowFix7Teeth.no_single_rootSuccess7
#print axioms AspisRefine.BorrowFix7Teeth.no_single_rootSuccess7

#check @AspisRefine.BorrowFix7Fresh.transferN_decodes7
#print axioms AspisRefine.BorrowFix7Fresh.transferN_decodes7

#check @AspisRefine.BorrowFix7Fresh.transferN_physical7
#print axioms AspisRefine.BorrowFix7Fresh.transferN_physical7

#check @AspisRefine.BorrowFix7Fresh.byte_transferN7
#print axioms AspisRefine.BorrowFix7Fresh.byte_transferN7

#check @AspisRefine.BorrowFix7Fresh.freshRoots_physical7
#print axioms AspisRefine.BorrowFix7Fresh.freshRoots_physical7

#check @AspisRefine.BorrowFix7Fresh.fresh_joint_premises7
#print axioms AspisRefine.BorrowFix7Fresh.fresh_joint_premises7

#check @AspisRefine.BorrowFix7Fresh.fresh_satisfier7
#print axioms AspisRefine.BorrowFix7Fresh.fresh_satisfier7

#check @AspisRefine.BorrowFix7Fresh.fresh_conclusion7
#print axioms AspisRefine.BorrowFix7Fresh.fresh_conclusion7
