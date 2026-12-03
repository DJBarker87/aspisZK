import AspisDepositStages16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem ne_false16' (row : AspisContracts.SdkTypeModels.poolPubkeyEq)
    {p q : solana_pubkey.Pubkey} {b : Bool}
    (observed : core.cmp.PartialEq.ne.trait_default
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey p q = .ok b) (hb : ¬ b = true) : p = q := by
  have hf : b = false := by cases b <;> simp_all
  subst hf
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at row
  simpa [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,row,lift,bind_tc_eq] using observed

theorem ne_false16 (row : AspisContracts.SdkTypeModels.poolPubkeyEq)
    {p q : solana_pubkey.Pubkey}
    (observed : core.cmp.PartialEq.ne.trait_default
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey p q = .ok false) : p = q := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at row
  simpa [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,row,lift,bind_tc_eq] using observed

theorem plan_identity16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (plan : vault.LegacyDepositTransferPlanV1)
    (success : ∃ rent, pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize false rent = .ok (.Ok (.Spl plan))) :
    vault.plan_legacy_deposit_transfer_from_identity_v1 pool (a 0).key inputs.master.identity
      (TokenSlice10 a) inputs.amount = .ok (.Ok plan) := by
  obtain ⟨rent, success⟩ := success
  unfold pair_forest.plan_deposit_transfer_v1 at success
  simp only [Bool.false_eq_true, ite_false] at success
  rw [token_end10] at success
  simp only [lift,bind_ok,uncurry_apply_pair] at success
  rw [token_suffix10] at success
  have tokenAt : Slice.index_usize (TokenSlice10 a) 4#usize = .ok (a 7) := by
    simp [TokenSlice10,Slice.index_usize]
  have masterAt : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok (a 0) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX]
  simp only [tokenAt,masterAt,bind_ok,uncurry_apply_pair] at success
  accepted_steps success
  all_goals
    have he := pair_forest.DepositTransferPlanV1.Spl.inj (core.result.Result.Ok.inj (Result.ok_injective success))
    subst he
    cases ‹core.result.Result vault.LegacyDepositTransferPlanV1 _› <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at *
    subst_vars; assumption

theorem identity_vault16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1) (amount : U32)
    (plan : vault.LegacyDepositTransferPlanV1)
    (unique : Function.Injective (fun i => (a i).key))
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (success : vault.plan_legacy_deposit_transfer_from_identity_v1 pool (a 0).key identity
      (TokenSlice10 a) amount = .ok (.Ok plan)) :
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump) := by
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1 at success
  rw [exact_five10 a unique row] at success
  simp only [bind_ok,uncurry_apply_pair] at success
  simp [Array.index_usize,Array.make] at success
  accepted_steps success
  all_goals repeat' (source_option10 success <;> accepted_steps success)
  all_goals
    have found : ∃ out : solana_pubkey.Pubkey × U8,
        vault.pool_v1_vault_token_account_address pool (a 0).key = .ok out ∧ (a 6).key = out.1 := by
      refine ⟨_,by assumption,?_⟩
      first
      | exact ne_false16 row (by assumption)
      | exact ne_false16' row (by assumption) (by assumption)
    obtain ⟨out,returned,matched⟩ := found
    exact ⟨out.2,by simpa only [matched] using returned⟩

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem vault16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump) := by
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨inputs,header,plan,load,hnat,select,planned⟩ := handler_same_page16 pool a data rent runtime runtimeOut handler
  exact identity_vault16 pool a inputs.master.identity inputs.amount plan unique fixed.1
    (plan_identity16 pool a inputs plan ⟨rent, planned⟩)

#print axioms ne_false16
#print axioms plan_identity16
#print axioms identity_vault16
#print axioms vault16
end AspisRefine.BorrowFix16
end
