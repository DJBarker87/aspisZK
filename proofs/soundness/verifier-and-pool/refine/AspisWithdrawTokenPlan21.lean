import AspisWithdrawTokenBase21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix21
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

def ObsTokenPlan21 (pool token loader system : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (base : account_write.AccountCopyV1)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 11) = .ok (.Ok (g 11),r 11) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 11) = .ok (Array.to_slice MintImage14) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 12) = .ok (.Ok (g 12),r 12) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 12) =
    .ok (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) (1#u8)).copied_data.deref ∧
  solana_account_info.AccountInfo.try_borrow_data (a 13) = .ok (.Ok (g 13),r 13) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 13) =
    .ok (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) (0#u8)).copied_data.deref ∧
  solana_account_info.AccountInfo.data_is_empty (a 14) = .ok true ∧
  solana_pubkey.Pubkey.find_program_address (VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0)) pool = .ok ((a 14).key,hints.vault_authority) ∧
  solana_pubkey.Pubkey.create_program_address (VaultSeeds18 (bytes 0) hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
  solana_sdk_ids.bpf_loader.id = .ok loader ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧ solana_sdk_ids.system_program.id = .ok system

-- Matching the local account abbreviation to its fixed metadata requires
-- transparent elaboration; this changes no reduction or resource limit.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem token_plan21 (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (base : account_write.AccountCopyV1) (g : Fin 18 → Guard14) (r : Fin 18 → Release14)
    (unique : Function.Injective (fun i => (raw i).key)) (tokenKey : (raw 15).key = token)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (Accounts20 pool token loader system nativeLoader raw) i) = .ok (bytes i))
    (rent : solana_rent.Rent)
    (obs : ObsTokenPlan21 pool token loader system (Accounts20 pool token loader system nativeLoader raw)
      bytes hints base g r) (delivery : Array U8 32#usize := Array.repeat 32#usize 0#u8) :
    let a := Accounts20 pool token loader system nativeLoader raw
    pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0)
      (MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump)
      ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ 11#usize hints false rent =
      .ok (.Ok (some (.Spl (Plan21 token a hints.vault_authority)))) := by
  dsimp only
  let a := Accounts20 pool token loader system nativeLoader raw
  change pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0)
    (MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump)
    ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery)⟩ 11#usize hints false rent =
    .ok (.Ok (some (.Spl (Plan21 token a hints.vault_authority))))
  have uniqueA : Function.Injective (fun i => (a i).key)  := by simpa only [a,corrected_key20] using unique
  have ctor (i : Fin 18) : solana_pubkey.Pubkey.new_from_array (bytes ⟨i.val,by omega⟩) = .ok (a i).key :=
    fixed.2.1.1 _ _ (by simpa [Key19,a] using returned ⟨i.val,by omega⟩)
  have masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok (bytes 0) := returned 0
  have tbytes : solana_pubkey.Pubkey.to_bytes token = .ok (bytes 15) := by
    have value : solana_pubkey.Pubkey.to_bytes (a 15).key = .ok (bytes 15) := returned 15
    simpa only [a,corrected_key20,tokenKey] using value
  have asref := fixed.2.2.2.2.2.2.2.2.1 _ _ masterBytes
  obtain ⟨bm,rm,bv,rv,bd,rd,empty,authPda,vaultPda,loaderId,tokenId,systemId⟩ := obs
  have eqRow := fixed.1
  have combinator := fixed.2.2.2.2.2.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  have sourceParse := token_parses14 base token (a 11).key (a 14).key (bytes 11) (bytes 14) 1#u8 (ctor 11) (ctor 14)
  have destParse := token_parses14 base token (a 11).key (a 13).key (bytes 11) (bytes 13) 0#u8 (ctor 11) (ctor 13)
  have programOk : processor.require_token_program_account (a 15) = .ok (.Ok ()) := by
    simp [processor.require_token_program_account,processor.supported_program_loader,
      a,Accounts20,Accounts19,tokenKey,tokenId,loaderId,eqRow,core.cmp.impls.PartialEqShared.ne,
      core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,lift,bind_tc_eq]
  have end16 : Usize.wrapping_add 11#usize 5#usize = 16#usize := usize_add_eq _ _ _ (by decide)
  have authorityAddress : vault.pool_v1_vault_authority_address pool (a 0).key =
      .ok ((a 14).key,hints.vault_authority) := by
    simpa only [vault.pool_v1_vault_authority_address,asref,VaultSeeds14,lift,bind_ok] using authPda
  have vaultMatch : AspisX2.registry.stored_bump_address_matches
      (VaultSeeds18 (bytes 0) hints.vault_token_account) pool (a 12).key = .ok true := by
    simp [AspisX2.registry.stored_bump_address_matches,vaultPda,combinator,
      AspisX2.registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
      AspisX2.registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,eqRow,a,lift,bind_tc_eq]
  change AspisX2.registry.stored_bump_address_matches
    (Array.to_slice (Array.make 3#usize [vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,
      Array.to_slice (bytes 0),Array.to_slice (Array.make 1#usize [hints.vault_token_account])]))
    pool (a 12).key = .ok true at vaultMatch
  have d0 : core.num.U64.from_le_bytes (AmountArray10 0#u8) = 0#u64 := by rfl
  have d1 : core.num.U64.from_le_bytes (AmountArray10 1#u8) = 1#u64 := by rfl
  have tokenAt : Slice.index_usize (Token18 a) 4#usize = .ok (a 15) := by simp [Token18,Slice.index_usize]
  have metadata : (a 11).owner = token ∧ (a 12).owner = token ∧ (a 13).owner = token ∧
      (a 11).executable = false ∧ (a 12).executable = false ∧ (a 13).executable = false ∧
      (a 11).is_signer = false ∧ (a 12).is_signer = false ∧ (a 13).is_signer = false ∧
      (a 11).is_writable = false ∧ (a 12).is_writable = true ∧ (a 13).is_writable = true ∧
      (a 14).owner = system ∧ (a 14).is_signer = false ∧ (a 14).is_writable = false ∧ (a 14).executable = false ∧
      (a 15).key = token ∧ (a 15).is_signer = false ∧ (a 15).is_writable = false ∧ (a 15).executable = true := by
    simp [a,Accounts20,Accounts19,tokenKey]
  obtain ⟨o11,o12,o13,e11,e12,e13,s11,s12,s13,w11,w12,w13,o14,s14,w14,e14,k15,s15,w15,e15⟩ := metadata
  have c11 : solana_pubkey.Pubkey.new_from_array (bytes 11) = .ok (a 11).key := ctor 11
  have c13 : solana_pubkey.Pubkey.new_from_array (bytes 13) = .ok (a 13).key := ctor 13
  have five := exact_five21 a uniqueA fixed.1
  have built := checked_plan21 fixed token a hints.vault_authority tokenId
  dsimp only [a] at *
  simp only [pair_forest.plan_terminal_withdrawal_v1,Bool.false_eq_true,ite_false,end16,lift,bind_ok,token_suffix21,
    tokenAt,programOk,WithdrawalValue19,
    c13,pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault,
    core.result.Result.Insts.CoreOpsTry.branch]
  simp [-corrected_key20,-corrected_data20,vault.plan_legacy_withdrawal_transfer_from_identity_v1,five,c13,
    Array.index_usize,Array.make_val,MasterValue12,WithdrawalValue19,tokenId,tbytes,c11,
    eqRow,tokenKey,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,
    core.array.equality.PartialEqArray.ne,byte_array_eq3,vault.require_token_owned_account,bm,rm,bv,rv,bd,rd,mint_parses14,sourceParse,destParse,
    empty,vault.withdrawal_vault_authority_v1,vault.withdrawal_vault_address_ok_v1,asref,authorityAddress,vaultMatch,
    systemId,built,
    o11,o12,o13,e11,e12,e13,s11,s12,s13,w11,w12,w13,o14,s14,w14,e14,k15,s15,w15,e15,d0,d1,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms token_plan21
end AspisRefine.BorrowFix21
end
