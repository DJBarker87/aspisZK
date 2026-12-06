import AspisDepositTokenImages14
import AspisDepositUnique14

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
open AspisRefine.BorrowFix2
attribute [local instance] Classical.propDecidable

abbrev Guard14 := core.cell.Ref (Slice U8)
abbrev Release14 := core.result.Result Guard14 solana_program_error.ProgramError → Unit

def VaultSeeds14 (seed : Slice U8) (poolBytes : Array U8 32#usize) : Slice (Slice U8) :=
  Array.to_slice (Array.make 2#usize [seed,Array.to_slice poolBytes])

def Plan14 (token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo) :
    vault.LegacyDepositTransferPlanV1 :=
  { instruction := transferOne2 token (a 4).key (a 3).key (a 6).key (a 5).key
    source := (a 4).key, mint := (a 3).key, vault := (a 6).key, authority := (a 5).key
    amount := 1#u64, source_before := 1#u64, source_after := 0#u64
    vault_before := 0#u64, vault_after := 1#u64, decimals := 0#u8 }

def ObsPlan14 (pool token loader vaultAuthority : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (vaultBump authorityBump : U8) (base : account_write.AccountCopyV1)
    (g : Fin 3 → Guard14) (r : Fin 3 → Release14) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 3) = .ok (.Ok (g 0),r 0) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 0) = .ok (Array.to_slice MintImage14) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 4) = .ok (.Ok (g 1),r 1) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 1) =
    .ok (TokenImage10 base token (Head14 mint sourceAuthorityBytes) (1#u8)).copied_data.deref ∧
  solana_account_info.AccountInfo.try_borrow_data (a 6) = .ok (.Ok (g 2),r 2) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 2) =
    .ok (TokenImage10 base token (Head14 mint vaultAuthorityBytes) (0#u8)).copied_data.deref ∧
  solana_pubkey.Pubkey.to_bytes token = .ok tokenBytes ∧
  solana_pubkey.Pubkey.new_from_array mint = .ok (a 3).key ∧
  solana_pubkey.Pubkey.new_from_array sourceAuthorityBytes = .ok (a 5).key ∧
  solana_pubkey.Pubkey.new_from_array vaultAuthorityBytes = .ok vaultAuthority ∧
  solana_pubkey.Pubkey.find_program_address (VaultSeeds14 vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED poolBytes) pool =
    .ok ((a 6).key,vaultBump) ∧
  solana_pubkey.Pubkey.find_program_address (VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED poolBytes) pool =
    .ok (vaultAuthority,authorityBump) ∧
  solana_sdk_ids.bpf_loader.id = .ok loader ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token

theorem clone_bytes14 (bytes : List U8) :
    List.clone (liftFun1 core.clone.impls.CloneU8.clone) bytes = .ok ⟨bytes,rfl⟩ := by
  have hc := List.clone_spec (clone := core.clone.CloneU8.clone) (l := bytes) (by intro x hx; rfl)
  cases h : List.clone (liftFun1 core.clone.impls.CloneU8.clone) bytes with
  | ret out =>
    simp only [h,WP.spec_ok] at hc
    congr 1
    exact Subtype.ext hc.1
  | vis e k => simp [h] at hc
  | div => simp [h] at hc

/-- The transfer plan is derived from primitive observations and parsed
images, with all eight account keys checked by the actual source scan. -/
theorem plan_relative14
    (pool token loader vaultAuthority : solana_pubkey.Pubkey)
    (raw : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes : Array U8 32#usize)
    (vaultBump authorityBump : U8) (base : account_write.AccountCopyV1)
    (g : Fin 3 → Guard14) (r : Fin 3 → Release14)
    (inputs : pair_forest.DepositInputsV1) (fixed : Fixed10)
    (unique : Function.Injective (fun i => (raw i).key))
    (tokenKey : (raw 7).key = token)
    (amount : inputs.amount = 1#u32)
    (mintBinding : inputs.master.identity.asset_mint = mint)
    (tokenBinding : inputs.master.identity.token_program = tokenBytes)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (raw 0).key = .ok poolBytes)
    (rent : solana_rent.Rent)
    (obs : ObsPlan14 pool token loader vaultAuthority (Accounts13 pool token loader raw)
      poolBytes mint tokenBytes sourceAuthorityBytes vaultAuthorityBytes vaultBump authorityBump base g r) :
    let a := Accounts13 pool token loader raw
    pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize false rent = .ok (.Ok (.Spl (Plan14 token a))) := by
  dsimp only
  let a := Accounts13 pool token loader raw
  have uniqueA : Function.Injective (fun i => (a i).key) := unique
  obtain ⟨bm,rm,bs,rs,bv,rv,tbytes,mctor,sctor,vctor,vfind,afind,loaderId,tokenId⟩ := obs
  have eqRow := fixed.1
  have metaRow := fixed.2.2.1
  have asRef := fixed.2.2.2.2.2.2.2.2.1 (raw 0).key poolBytes masterBytes
  have vs : vault.pool_v1_vault_token_account_address pool (raw 0).key = .ok ((raw 6).key,vaultBump) := by
    simpa [vault.pool_v1_vault_token_account_address,asRef,VaultSeeds14,Accounts13,lift,bind_tc_eq] using vfind
  have va : vault.pool_v1_vault_authority_address pool (raw 0).key = .ok (vaultAuthority,authorityBump) := by
    simpa [vault.pool_v1_vault_authority_address,asRef,VaultSeeds14,Accounts13,lift,bind_tc_eq] using afind
  have sourceParse := token_parses14 base token (a 3).key (a 5).key mint sourceAuthorityBytes (1#u8) mctor sctor
  have vaultParse := token_parses14 base token (a 3).key vaultAuthority mint vaultAuthorityBytes (0#u8) mctor vctor
  have scan := unique_eight14 a uniqueA fixed.1 fixed.2.1
  have five := exact_five10 a uniqueA fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  have count : pair_forest.require_exact_account_count (EntrySlice10 a) (8#usize) = .ok (.Ok ()) := by
    simp [pair_forest.require_exact_account_count,EntrySlice10,Slice.len]
  have programOk : processor.require_token_program_account (a 7) = .ok (.Ok ()) := by
    simp [processor.require_token_program_account,processor.supported_program_loader,
      a,Accounts13,tokenKey,tokenId,loaderId,eqRow,core.cmp.impls.PartialEqShared.ne,
      core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,lift,bind_tc_eq]
  have tokenAt : Slice.index_usize (TokenSlice10 a) (4#usize) = .ok (a 7) := by
    simp [TokenSlice10,Slice.index_usize]
  have masterAt : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX = .ok (a 0) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_MASTER_ACCOUNT_INDEX]
  change pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs (3#usize) (8#usize) false rent = _
  unfold pair_forest.plan_deposit_transfer_v1
  simp only [Bool.false_eq_true,ite_false,count,scan,try_ok10,bind_ok,uncurry_apply_pair,lift,token_end10,token_suffix10,tokenAt,masterAt,programOk]
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1
  rw [five]
  simp only [bind_ok,uncurry_apply_pair,Array.index_usize,Array.make_val]
  simp [a,Accounts13] at bm bs bv mctor sctor sourceParse vaultParse
  have d0 : core.num.U64.from_le_bytes (AmountArray10 (0#u8)) = 0#u64 := by rfl
  have d1 : core.num.U64.from_le_bytes (AmountArray10 (1#u8)) = 1#u64 := by rfl
  have base_one14 : vault.value_to_base_units_v1 1#u32 0#u8 = .ok (.Ok 1#u64) := by
    have unit0 : vault.value_unit_from_decimals 0#u8 = .ok (.Ok 1#u64) := by
      first | rfl | decide | (unfold vault.value_unit_from_decimals; rfl) | simp [vault.value_unit_from_decimals]
    unfold vault.value_to_base_units_v1
    rw [unit0]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.lift]
    first | rfl | decide | simp
  have sub : U64.checked_sub (1#u64) (1#u64) = some (0#u64) := by decide
  have add : U64.checked_add (0#u64) (1#u64) = some (1#u64) := by decide
  have b1 : 1 ≤ Usize.max := by scalar_tac
  have b9 : 9 ≤ Usize.max := by scalar_tac
  have b10 : 10 ≤ Usize.max := by scalar_tac
  simp [mintBinding,tokenBinding,amount,tbytes,mctor,tokenId,tokenKey,eqRow,a,Accounts13,
    core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,
    core.array.equality.PartialEqArray.ne,core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq,byte_zip_self12,
    vault.require_token_owned_account,bm,rm,bs,rs,bv,rv,mint_parses14,sourceParse,vaultParse,vs,va,
    core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,
    Plan14,metaRow.1,metaRow.2,lift,bind_tc_eq]
  rw [d0,d1,base_one14]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rw [sub,add]
  simp only [lift,bind_ok]
  rw [encoded_one10]
  simp [vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT,AmountArray10,
    transferOne2,alloc.vec.Vec.with_capacity,alloc.vec.Vec.new,alloc.vec.Vec.push,alloc.vec.Vec.extend_from_slice,
    alloc.vec.Vec.from,alloc.vec.Vec.from_val,alloc.vec.Vec.val,alloc.slice.Slice.into_vec,
    clone_bytes14,Array.to_slice,Array.make_val,Slice.from_val,b1,b9,b10,U32.max,U32.numBits,lift,bind_tc_eq]

#print axioms clone_bytes14
#print axioms plan_relative14
end AspisRefine.BorrowFix14
end
