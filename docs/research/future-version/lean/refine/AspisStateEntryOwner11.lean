import EntryOwnerX21
import AspisStateInitializePlan11

/-! Status: target not yet established.
Use the ADOPTED EntryOwner clause verbatim from P1-ACC round 35. Its X21
receipt is P1-ACC round 36. Earlier pending definitions are historical;
this bridge assumes the adopted row, not an independently added equation. -/
noncomputable section
namespace AspisRefine.State.Initialize11
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool AspisRefine.Payment

/-- Compatibility with STATE's earlier opposite orientation. -/
theorem entry_owner_compat11 (accounts : Slice solana_account_info.AccountInfo)
    (root : Execution21) (entryOwner : AspisContracts.EntryOwner accounts root) :
    Fold8.EntryOwner8 accounts root.pre := by
  intro i account passed
  exact (entryOwner i account passed).symm

/-- Root-indexed AS8I vault exclusion; both planner provenance and the entry
owner equation are discharged from the source and adopted EntryOwner row.
Pool/System distinction remains an explicit selected-program observation. -/
theorem initialize_root_vault_exclusion11
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (root : Execution21)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (root.pre key).copied_data.deref))
    (program system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (programDistinct : program ≠ system)
    (accounts : Slice solana_account_info.AccountInfo)
    (entryOwner : AspisContracts.EntryOwner accounts root)
    (plan : pair_forest.InitializePlanV1)
    (planned : pair_forest.plan_initialize_accounts_v1 program accounts = .ok (.Ok plan)) :
    ∃ mint account,
      Slice.index_usize accounts 9#usize = .ok mint ∧
      Slice.index_usize accounts 10#usize = .ok account ∧
      ¬ Fold8.ExistingMarker8 program root.pre account.key := by
  obtain ⟨mint,account,hm,ha,hp⟩ := initialize_plan_vault11 program accounts plan planned
  exact ⟨mint,account,hm,ha,vault_plan_excludes_marker11 eqRow root.pre borrow program
    plan.expected_master mint.key system systemId programDistinct account
    (entryOwner 10#usize account ha).symm plan.vault_preparation hp⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @entry_owner_compat11
#check @initialize_root_vault_exclusion11
#print axioms entry_owner_compat11
#print axioms initialize_root_vault_exclusion11
end AspisRefine.State.Initialize11
end
