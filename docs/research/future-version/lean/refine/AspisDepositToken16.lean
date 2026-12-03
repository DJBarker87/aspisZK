import AspisDepositVault16
import AspisPoolDepositUnit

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

theorem transfer_built16 (token src mint dst authority : solana_pubkey.Pubkey)
    (amount : U64) (decimals : U8) (first middle out : alloc.vec.Vec U8)
    (beginOk : alloc.vec.Vec.push (alloc.vec.Vec.with_capacity U8 10#usize) 12#u8 = .ok first)
    (extendOk : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 first
      (Array.to_slice (core.num.U64.to_le_bytes amount)) = .ok middle)
    (lastOk : alloc.vec.Vec.push middle decimals = .ok out) :
    TransferChecked10 token src mint dst authority amount decimals = .ok
      {program_id := token, accounts := ⟨Array.to_slice (Array.make 4#usize
        [⟨src,false,true⟩,⟨mint,false,false⟩,⟨dst,false,true⟩,⟨authority,true,false⟩])⟩, data := out} := by
  have firstValues := push_values10 _ _ _ beginOk
  have middleValues := extend_bytes10 _ _ _ extendOk
  have finalValues := push_values10 _ _ _ lastOk
  have bytes : out.val = 12#u8 :: ((core.num.U64.to_le_bytes amount).val ++ [decimals]) := by
    rw [finalValues,middleValues,firstValues]
    simp [alloc.vec.Vec.with_capacity,Array.to_slice]
  unfold TransferChecked10
  simp only [lift,bind_ok]
  congr 1
  congr 1
  apply alloc.vec.Vec.ext
  simpa only [alloc.vec.Vec.val,Slice.from_val] using bytes.symm

/-- Every shared field and the entire instruction come from this same
successful plan, for arbitrary successful amounts and decimals. -/
theorem identity_token16
    (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1) (amount : U32)
    (plan : vault.LegacyDepositTransferPlanV1)
    (unique : Function.Injective (fun i => (a i).key)) (fixed : Fixed10)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (success : vault.plan_legacy_deposit_transfer_from_identity_v1 pool (a 0).key identity
      (TokenSlice10 a) amount = .ok (.Ok plan)) :
    plan.instruction.program_id = token ∧
    plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧ plan.vault = (a 6).key ∧
    plan.authority = (a 5).key ∧ (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = amount.val * unit.val) ∧
    TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals = .ok plan.instruction := by
  have metaRow := fixed.2.2.1
  have hunit := deposit_plan_unit pool (a 0).key identity (TokenSlice10 a) amount plan success
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1 at success
  rw [exact_five10 a unique fixed.1] at success
  simp only [bind_ok,uncurry_apply_pair] at success
  simp [Array.index_usize,Array.make] at success
  rw [tokenId] at success
  simp only [lift,bind_ok,uncurry_apply_pair,metaRow.1,metaRow.2,
    vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT] at success
  accepted_steps success
  all_goals repeat' (source_option10 success <;> accepted_steps success)
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective success)
    cases he
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_⟩
    · exact hunit
    · apply transfer_built16
      · assumption
      · assumption
      · assumption

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem token16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan,
      pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) data = .ok (.Ok inputs) ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok false ∧
      pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false = .ok (.Ok (.ExistingSamePage header,3#usize,8#usize)) ∧
      pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize false rent = .ok (.Ok (.Spl plan)) ∧
      plan.instruction.program_id = token ∧
      plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧ plan.vault = (a 6).key ∧
      plan.authority = (a 5).key ∧ (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
      TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
        plan.amount plan.decimals = .ok plan.instruction := by
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨inputs,header,plan,loaded,hnat,selected,planned⟩ := handler_same_page16 pool a data rent runtime runtimeOut handler
  exact ⟨inputs,header,plan,loaded,hnat,selected,planned,
    identity_token16 pool token a inputs.master.identity inputs.amount plan unique fixed tokenId
      (plan_identity16 pool a inputs plan ⟨rent, planned⟩)⟩

#print axioms transfer_built16
#print axioms identity_token16
#print axioms token16
end AspisRefine.BorrowFix16
end
