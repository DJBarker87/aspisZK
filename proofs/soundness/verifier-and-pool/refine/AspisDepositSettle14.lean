import AspisDepositPlan14

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Validation parses the returned copy bytes, with no new Ref borrow. -/
theorem delta_relative14
    (token vaultAuthority : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (tokenKey : (a 7).key = token) (fixed : Fixed10)
    (base : account_write.AccountCopyV1)
    (mint sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok (a 3).key)
    (sourceCtor : solana_pubkey.Pubkey.new_from_array sourceAuthorityBytes = .ok (a 5).key)
    (vaultCtor : solana_pubkey.Pubkey.new_from_array vaultAuthorityBytes = .ok vaultAuthority)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) :
    vault.validate_exact_deposit_delta_v1 (TokenSlice10 a) (Plan14 token a)
      (TokenImage10 base token (Head14 mint sourceAuthorityBytes) (0#u8)).copied_data.deref
      (TokenImage10 base token (Head14 mint vaultAuthorityBytes) (1#u8)).copied_data.deref = .ok (.Ok ()) := by
  have sourceParse := token_parses14 base token (a 3).key (a 5).key mint sourceAuthorityBytes (0#u8) mintCtor sourceCtor
  have vaultParse := token_parses14 base token (a 3).key vaultAuthority mint vaultAuthorityBytes (1#u8) mintCtor vaultCtor
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have d0 : core.num.U64.from_le_bytes (AmountArray10 (0#u8)) = 0#u64 := by rfl
  have d1 : core.num.U64.from_le_bytes (AmountArray10 (1#u8)) = 1#u64 := by rfl
  simp [vault.validate_exact_deposit_delta_v1,exact_five10 a unique fixed.1,
    Slice.index_usize,Array.index_usize,Array.make_val,Plan14,tokenKey,tokenId,eqRow,
    core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,sourceParse,vaultParse,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,d0,d1]

def ObsSettle14 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (sourceHead vaultHead : Array U8 64#usize)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit) : Prop :=
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 4) = .ok (a 4,back 4) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 3) = .ok (a 3,back 3) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 6) = .ok (a 6,back 6) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 5) = .ok (a 5,back 5) ∧
  solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a 7) = .ok (a 7,back 7) ∧
  account_write.invoke_copy_two_v1 (Plan14 token a).instruction (SettlementSlice10 a) 0#usize 2#usize =
    .ok (.Ok (SourceCopy10 token a cells lamports base sourceHead,VaultCopy10 token a cells lamports base vaultHead))

theorem source_copy_bytes14 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (head : Array U8 64#usize) :
    (SourceCopy10 token a cells lamports base head).copied_data.deref =
      (TokenImage10 base token head (0#u8)).copied_data.deref := by
  simp [SourceCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val]

theorem vault_copy_bytes14 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (head : Array U8 64#usize) :
    (VaultCopy10 token a cells lamports base head).copied_data.deref =
      (TokenImage10 base token head (1#u8)).copied_data.deref := by
  simp [VaultCopy10,PutData10,alloc.vec.Vec.deref,alloc.vec.Vec.val]

theorem settle_relative14
    (pool token vaultAuthority : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key))
    (tokenKey : (a 7).key = token) (fixed : Fixed10)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (base : account_write.AccountCopyV1) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (mint sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok (a 3).key)
    (sourceCtor : solana_pubkey.Pubkey.new_from_array sourceAuthorityBytes = .ok (a 5).key)
    (vaultCtor : solana_pubkey.Pubkey.new_from_array vaultAuthorityBytes = .ok vaultAuthority)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (back : Fin 8 → solana_account_info.AccountInfo → Unit)
    (obs : ObsSettle14 token a cells lamports base (Head14 mint sourceAuthorityBytes)
      (Head14 mint vaultAuthorityBytes) back) :
    pair_forest.settle_deposit_transfer_v1 solana pool runtime (EntrySlice10 a) 3#usize (.Spl (Plan14 token a)) =
      .ok (.Ok (),runtime) := by
  obtain ⟨c4,c3,c6,c5,c7,copy⟩ := obs
  obtain ⟨release,reorder⟩ := settlement_infos10 a unique fixed.1 _ _ _ _ _ c4 c3 c6 c5 c7
  have delta := delta_relative14 token vaultAuthority a unique tokenKey fixed base mint sourceAuthorityBytes
    vaultAuthorityBytes mintCtor sourceCtor vaultCtor tokenId
  have deltaCopy : vault.validate_exact_deposit_delta_v1 (TokenSlice10 a) (Plan14 token a)
      (SourceCopy10 token a cells lamports base (Head14 mint sourceAuthorityBytes)).copied_data.deref
      (VaultCopy10 token a cells lamports base (Head14 mint vaultAuthorityBytes)).copied_data.deref = .ok (.Ok ()) := by
    rw [source_copy_bytes14,vault_copy_bytes14]
    exact delta
  unfold pair_forest.settle_deposit_transfer_v1
  rw [token_end10]
  simp only [lift,bind_ok,uncurry_apply_pair,token_suffix10,reorder]
  have ss : Array.to_slice (Array.make 5#usize [a 4,a 3,a 6,a 5,a 7]) = SettlementSlice10 a := by
    apply Slice.ext
    simp [SettlementSlice10]
  simp only [processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_copy_two_v1,
    ss,copy,bind_ok,try_ok10,uncurry_apply_pair,deltaCopy]


#print axioms delta_relative14
#print axioms source_copy_bytes14
#print axioms vault_copy_bytes14
#print axioms settle_relative14
end AspisRefine.BorrowFix14
end
