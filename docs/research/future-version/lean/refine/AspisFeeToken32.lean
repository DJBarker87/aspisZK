import AspisWithdrawFeeToken28
import AspisWithdrawTokenPlan21
import AspisWithdrawSettle21
import AspisFeeL1Reduce30

/-! Round 10, step 2/3. The numbers of a fee withdrawal of one unit on a zero-decimal mint.

The no-fee satisfier fixes a vault holding one base unit and a withdrawal of one unit (`Plan21`).
A fee withdrawal needs the vault to hold amount + fee (`prepare_fee27`), so this module generalises
the plan record to the two-unit vault: the withdrawal plan `WPlan32` (vault 2 to 1, destination 0 to
1) and the fee plan `FPlan32` as prepare returns it (vault 1 to 0 after the checked reduction by the
withdrawal amount, fee payout 0 to 1). Both transfers are the one-unit TransferChecked of
`transferOne2`.

`identity_plan32` is the forward evaluation of `plan_legacy_withdrawal_transfer_from_identity_v1`
on any five-account slice (mint, vault, destination or payout, authority, token program) for the
two-unit vault; `token_plan32` and `fee_plan32` are its two uses on `Entry19`. The withdrawal
statement is the `Entry19` form of `token_plan21` and reduces to the eighteen-entry view `V19`.
No cell is evaluated numerically beyond the three constants 2, 1, 0. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.Fee27 AspisRefine.Fee28 AspisRefine.FeeL1
attribute [local instance] Classical.propDecidable

/-- A one-unit transfer plan on a zero-decimal mint from the vault, with the given vault balances. -/
def Plan32 (token vaultKey mintKey destKey authKey : solana_pubkey.Pubkey) (before after : U64) (bump : U8) :
    vault.LegacyWithdrawalTransferPlanV1 :=
  { instruction := AspisRefine.BorrowFix2.transferOne2 token vaultKey mintKey destKey authKey
    vault := vaultKey, mint := mintKey, destination := destKey, authority := authKey
    amount := 1#u64, vault_before := before, vault_after := after
    destination_before := 0#u64, destination_after := 1#u64, decimals := 0#u8, authority_bump := bump }

/-- The withdrawal plan against a two-unit vault. -/
def WPlan32 (token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo) (bump : U8) :
    vault.LegacyWithdrawalTransferPlanV1 :=
  Plan32 token (a 12).key (a 11).key (a 13).key (a 14).key 2#u64 1#u64 bump

/-- The fee plan as the vault planner returns it (before prepare's checked reduction). -/
def FRaw32 (token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo) (bump : U8) :
    vault.LegacyWithdrawalTransferPlanV1 :=
  Plan32 token (a 12).key (a 11).key (a 16).key (a 14).key 2#u64 1#u64 bump

/-- The fee plan prepare returns: vault 2 - 1 = 1 before the fee, 1 - 1 = 0 after it. -/
def FPlan32 (token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo) (bump : U8) :
    vault.LegacyWithdrawalTransferPlanV1 :=
  Plan32 token (a 12).key (a 11).key (a 16).key (a 14).key 1#u64 0#u64 bump

theorem fee_adjusted32 (token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo) (bump : U8) :
    FeeAdjusted27 (some (WPlan32 token a bump)) (FRaw32 token a bump) (some (FPlan32 token a bump)) := by
  refine ⟨1#u64,0#u64,?_,?_,rfl⟩
  · show U64.checked_sub 2#u64 1#u64 = some 1#u64
    decide
  · show U64.checked_sub 1#u64 1#u64 = some 0#u64
    decide

/-- The checked builder at a two-unit vault, one unit, zero decimals. -/
theorem checked_plan32 (fixed : Fixed10) (token vaultKey mintKey destKey authKey : solana_pubkey.Pubkey) (bump : U8)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) :
    vault.withdrawal_plan_from_checked_values_v1 mintKey vaultKey destKey authKey
      1#u32 2#u64 0#u64 0#u8 bump =
      .ok (.Ok (Plan32 token vaultKey mintKey destKey authKey 2#u64 1#u64 bump)) := by
  have metaRow := fixed.2.2.1
  unfold AspisContracts.SdkInstructionBuilders.poolAccountMeta at metaRow
  have sub : U64.checked_sub (2#u64) (1#u64) = some (1#u64) := by decide
  have add : U64.checked_add (0#u64) (1#u64) = some (1#u64) := by decide
  have b1 : 1 ≤ Usize.max := by scalar_tac
  have b9 : 9 ≤ Usize.max := by scalar_tac
  have b10 : 10 ≤ Usize.max := by scalar_tac
  simp only [vault.withdrawal_plan_from_checked_values_v1,base_one21,core.result.Result.Insts.CoreOpsTry.branch,
    promote_one10,sub,add,lift,bind_ok,encoded_one10]
  simp [Plan32,vault.SPL_TOKEN_TRANSFER_CHECKED_DISCRIMINANT,AmountArray10,
    AspisRefine.BorrowFix2.transferOne2,alloc.vec.Vec.with_capacity,alloc.vec.Vec.new,alloc.vec.Vec.push,
    alloc.vec.Vec.extend_from_slice,alloc.vec.Vec.from,alloc.vec.Vec.from_val,alloc.vec.Vec.val,
    alloc.slice.Slice.into_vec,clone_bytes14,Array.to_slice,Array.make_val,Slice.from_val,
    metaRow.1,metaRow.2,tokenId,b1,b9,b10,U32.max,U32.numBits,lift,bind_tc_eq]

/-- The metadata the planner's account checks read: owners, signer, writable and executable flags
of the five slice entries (mint, vault, destination or payout, authority, token program). -/
def FiveMeta32 (system token : solana_pubkey.Pubkey)
    (m v d au tk : solana_account_info.AccountInfo) : Prop :=
  m.owner = token ∧ v.owner = token ∧ d.owner = token ∧
  m.executable = false ∧ v.executable = false ∧ d.executable = false ∧
  m.is_signer = false ∧ v.is_signer = false ∧ d.is_signer = false ∧
  m.is_writable = false ∧ v.is_writable = true ∧ d.is_writable = true ∧
  au.owner = system ∧ au.is_signer = false ∧ au.is_writable = false ∧ au.executable = false ∧
  tk.key = token ∧ tk.is_signer = false ∧ tk.is_writable = false ∧ tk.executable = true

/-- Forward evaluation of the identity planner on a five-account slice against a two-unit vault.
The slice is any slice whose `exact_five` check returns the five infos; the destination is the
withdrawal destination or the fee payout. -/
theorem identity_plan32 (fixed : Fixed10) (pool token loader system : solana_pubkey.Pubkey)
    (masterAcc m v d au tk : solana_account_info.AccountInfo) (S : Slice solana_account_info.AccountInfo)
    (masterB mintB tokenB dstB authB deployment registry authority binding : Array U8 32#usize)
    (masterBump : U8) (vh : vault.VaultBumpHintsV1) (base : account_write.AccountCopyV1)
    (gm gv gd : Guard14) (rm rv rd : Release14) (vaultAmount : U8 := 2#u8)
    (five : vault.exact_five_withdrawal_accounts S = .ok (.Ok (Array.make 5#usize [m,v,d,au,tk]),fun _ => ()))
    (masterBytes : solana_pubkey.Pubkey.to_bytes masterAcc.key = .ok masterB)
    (tbytes : solana_pubkey.Pubkey.to_bytes token = .ok tokenB)
    (mCtor : solana_pubkey.Pubkey.new_from_array mintB = .ok m.key)
    (dCtor : solana_pubkey.Pubkey.new_from_array dstB = .ok d.key)
    (aCtor : solana_pubkey.Pubkey.new_from_array authB = .ok au.key)
    (bm : solana_account_info.AccountInfo.try_borrow_data m = .ok (.Ok gm,rm))
    (rm' : core.cell.Ref.Insts.CoreOpsDerefDeref.deref gm = .ok (Array.to_slice MintImage14))
    (bv : solana_account_info.AccountInfo.try_borrow_data v = .ok (.Ok gv,rv))
    (rv' : core.cell.Ref.Insts.CoreOpsDerefDeref.deref gv =
      .ok (TokenImage10 base token (Head14 mintB authB) 2#u8).copied_data.deref)
    (bd : solana_account_info.AccountInfo.try_borrow_data d = .ok (.Ok gd,rd))
    (rd' : core.cell.Ref.Insts.CoreOpsDerefDeref.deref gd =
      .ok (TokenImage10 base token (Head14 mintB dstB) 0#u8).copied_data.deref)
    (empty : solana_account_info.AccountInfo.data_is_empty au = .ok true)
    (authPda : solana_pubkey.Pubkey.find_program_address (VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED masterB) pool =
      .ok (au.key,vh.vault_authority))
    (vaultPda : solana_pubkey.Pubkey.create_program_address (VaultSeeds18 masterB vh.vault_token_account) pool =
      .ok (.Ok v.key))
    (loaderId : solana_sdk_ids.bpf_loader.id = .ok loader)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) (systemId : solana_sdk_ids.system_program.id = .ok system)
    (hmeta : FiveMeta32 system token m v d au tk) (distinct : v.key ≠ d.key) :
    vault.plan_legacy_withdrawal_transfer_from_identity_v1 pool masterAcc.key
      (MasterValue12 masterB mintB tokenB deployment registry authority binding 1#u32 masterBump).identity
      S d.key 1#u32 (some vh) =
      .ok (.Ok (Plan32 token v.key m.key d.key au.key 2#u64 1#u64 vh.vault_authority)) := by
  have asref := fixed.2.2.2.2.2.2.2.2.1 _ _ masterBytes
  obtain ⟨o11,o12,o13,e11,e12,e13,s11,s12,s13,w11,w12,w13,o14,s14,w14,e14,k15,s15,w15,e15⟩ := hmeta
  have eqRow := fixed.1
  have combinator := fixed.2.2.2.2.2.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  have sourceParse := token_parses14 base token m.key au.key mintB authB 2#u8 mCtor aCtor
  have destParse := token_parses14 base token m.key d.key mintB dstB 0#u8 mCtor dCtor
  have d0 : core.num.U64.from_le_bytes (AmountArray10 0#u8) = 0#u64 := by rfl
  have d2 : core.num.U64.from_le_bytes (AmountArray10 2#u8) = 2#u64 := by rfl
  have authorityAddress : vault.pool_v1_vault_authority_address pool masterAcc.key =
      .ok (au.key,vh.vault_authority) := by
    simpa only [vault.pool_v1_vault_authority_address,asref,VaultSeeds14,lift,bind_ok] using authPda
  have vaultMatch : AspisX2.registry.stored_bump_address_matches
      (VaultSeeds18 masterB vh.vault_token_account) pool v.key = .ok true := by
    simp [AspisX2.registry.stored_bump_address_matches,vaultPda,combinator,
      AspisX2.registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
      AspisX2.registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,eqRow,lift,bind_tc_eq]
  change AspisX2.registry.stored_bump_address_matches
    (Array.to_slice (Array.make 3#usize [vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED,
      Array.to_slice masterB,Array.to_slice (Array.make 1#usize [vh.vault_token_account])]))
    pool v.key = .ok true at vaultMatch
  have built := checked_plan32 fixed token v.key m.key d.key au.key vh.vault_authority tokenId
  simp [-corrected_key20,-corrected_data20,vault.plan_legacy_withdrawal_transfer_from_identity_v1,five,
    Array.index_usize,Array.make_val,MasterValue12,tokenId,tbytes,mCtor,dCtor,
    eqRow,k15,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,
    core.array.equality.PartialEqArray.ne,byte_array_eq3,vault.require_token_owned_account,bm,rm',bv,rv',bd,rd',
    mint_parses14,sourceParse,destParse,
    empty,vault.withdrawal_vault_authority_v1,vault.withdrawal_vault_address_ok_v1,asref,authorityAddress,vaultMatch,
    systemId,built,
    o11,o12,o13,e11,e12,e13,s11,s12,s13,w11,w12,w13,o14,s14,w14,e14,s15,w15,e15,d0,d2,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms identity_plan32

theorem token_suffix19 (a : Fin 19 → solana_account_info.AccountInfo) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice solana_account_info.AccountInfo)
      (Entry19 a) {start := 11#usize, «end» := 16#usize} = .ok (Token18 (V19 a)) := by
  simp [Entry19,Token18,V19,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    List.ofFn_succ,List.slice,Slice.drop]

theorem unique_v19 (a : Fin 19 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (a i).key)) :
    Function.Injective (fun i => (V19 a i).key) := by
  intro i j h
  have h2 := unique h
  apply Fin.ext
  have h3 := congrArg Fin.val h2
  by_cases hi : i.val < 16 <;> by_cases hj : j.val < 16 <;> simp [hi,hj] at h3 <;> omega

/-- The withdrawal planner on the 19-entry tuple against a two-unit vault: one unit to the destination. -/
theorem withdrawal_plan32 (fixed : Fixed10) (pool token loader system : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo)
    (masterB mintB tokenB dstB authB deployment registry authority binding profile release progB delivery : Array U8 32#usize)
    (masterBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (base : account_write.AccountCopyV1)
    (gm gv gd : Guard14) (rm rv rd : Release14) (fee : U32) (payout : Array U8 32#usize)
    (unique : Function.Injective (fun i => (a i).key))
    (masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterB)
    (tbytes : solana_pubkey.Pubkey.to_bytes token = .ok tokenB)
    (mCtor : solana_pubkey.Pubkey.new_from_array mintB = .ok (a 11).key)
    (dCtor : solana_pubkey.Pubkey.new_from_array dstB = .ok (a 13).key)
    (aCtor : solana_pubkey.Pubkey.new_from_array authB = .ok (a 14).key)
    (bm : solana_account_info.AccountInfo.try_borrow_data (a 11) = .ok (.Ok gm,rm))
    (rm' : core.cell.Ref.Insts.CoreOpsDerefDeref.deref gm = .ok (Array.to_slice MintImage14))
    (bv : solana_account_info.AccountInfo.try_borrow_data (a 12) = .ok (.Ok gv,rv))
    (rv' : core.cell.Ref.Insts.CoreOpsDerefDeref.deref gv =
      .ok (TokenImage10 base token (Head14 mintB authB) 2#u8).copied_data.deref)
    (bd : solana_account_info.AccountInfo.try_borrow_data (a 13) = .ok (.Ok gd,rd))
    (rd' : core.cell.Ref.Insts.CoreOpsDerefDeref.deref gd =
      .ok (TokenImage10 base token (Head14 mintB dstB) 0#u8).copied_data.deref)
    (empty : solana_account_info.AccountInfo.data_is_empty (a 14) = .ok true)
    (authPda : solana_pubkey.Pubkey.find_program_address (VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED masterB) pool =
      .ok ((a 14).key,hints.vault_authority))
    (vaultPda : solana_pubkey.Pubkey.create_program_address (VaultSeeds18 masterB hints.vault_token_account) pool =
      .ok (.Ok (a 12).key))
    (loaderId : solana_sdk_ids.bpf_loader.id = .ok loader)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) (systemId : solana_sdk_ids.system_program.id = .ok system)
    (hmeta : FiveMeta32 system token (a 11) (a 12) (a 13) (a 14) (a 15)) (o15 : (a 15).owner = loader)
    (rent : solana_rent.Rent) :
    pair_forest.plan_terminal_withdrawal_v1 pool (Entry19 a) (a 0)
      (MasterValue12 masterB mintB tokenB deployment registry authority binding 1#u32 masterBump)
      ⟨profile,release,progB,.Withdrawal (WithdrawalValue19 masterB deployment dstB delivery fee payout)⟩ 11#usize hints false rent =
      .ok (.Ok (some (.Spl (WPlan32 token a hints.vault_authority)))) := by
  have end16 : Usize.wrapping_add 11#usize 5#usize = 16#usize := usize_add_eq _ _ _ (by decide)
  have tokenAt : Slice.index_usize (Token18 (V19 a)) 4#usize = .ok (a 15) := by
    simp [Token18,Slice.index_usize,V19]
  obtain ⟨o11,o12,o13,e11,e12,e13,s11,s12,s13,w11,w12,w13,o14,s14,w14,e14,k15,s15,w15,e15⟩ := hmeta
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have programOk : processor.require_token_program_account (a 15) = .ok (.Ok ()) := by
    simp [processor.require_token_program_account,processor.supported_program_loader,
      k15,tokenId,loaderId,eqRow,core.cmp.impls.PartialEqShared.ne,
      core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,lift,bind_tc_eq,e15,o15,s15,w15]
  have five : vault.exact_five_withdrawal_accounts (Token18 (V19 a)) =
      .ok (.Ok (Array.make 5#usize [a 11,a 12,a 13,a 14,a 15]),fun _ => ()) :=
    exact_five21 (V19 a) (unique_v19 a unique) fixed.1
  have distinct : (a 12).key ≠ (a 13).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have hcore := identity_plan32 fixed pool token loader system (a 0) (a 11) (a 12) (a 13) (a 14) (a 15)
    (Token18 (V19 a)) masterB mintB tokenB dstB authB deployment registry authority binding masterBump
    ⟨hints.vault_authority,hints.vault_token_account⟩ base gm gv gd rm rv rd 2#u8 five masterBytes tbytes mCtor dCtor aCtor
    bm rm' bv rv' bd rd' empty authPda vaultPda loaderId tokenId systemId
    ⟨o11,o12,o13,e11,e12,e13,s11,s12,s13,w11,w12,w13,o14,s14,w14,e14,k15,s15,w15,e15⟩ distinct
  simp only [pair_forest.plan_terminal_withdrawal_v1,Bool.false_eq_true,ite_false,end16,lift,bind_ok,token_suffix19,tokenAt,programOk,
    WithdrawalValue19,dCtor,pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault,
    core.result.Result.Insts.CoreOpsTry.branch,hcore]
  rfl

#print axioms token_suffix19
#print axioms unique_v19
#print axioms withdrawal_plan32

/-- The fee planner on the 19-entry tuple against the same two-unit vault: one unit to the payout. -/
theorem fee_plan32 (fixed : Fixed10) (pool token loader system : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (back : Fin 19 → solana_account_info.AccountInfo → Unit)
    (masterB mintB tokenB dstB payoutB authB deployment registry authority binding profile release progB delivery : Array U8 32#usize)
    (masterBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (base : account_write.AccountCopyV1)
    (gm gv gp : Guard14) (rm rv rp : Release14)
    (unique : Function.Injective (fun i => (a i).key))
    (clones : ∀ i ∈ ([11,12,16,14,15] : List (Fin 19)),
      solana_account_info.AccountInfo.Insts.CoreCloneClone.clone (a i) = .ok (a i,back i))
    (masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterB)
    (tbytes : solana_pubkey.Pubkey.to_bytes token = .ok tokenB)
    (mCtor : solana_pubkey.Pubkey.new_from_array mintB = .ok (a 11).key)
    (pCtor : solana_pubkey.Pubkey.new_from_array payoutB = .ok (a 16).key)
    (aCtor : solana_pubkey.Pubkey.new_from_array authB = .ok (a 14).key)
    (bm : solana_account_info.AccountInfo.try_borrow_data (a 11) = .ok (.Ok gm,rm))
    (rm' : core.cell.Ref.Insts.CoreOpsDerefDeref.deref gm = .ok (Array.to_slice MintImage14))
    (bv : solana_account_info.AccountInfo.try_borrow_data (a 12) = .ok (.Ok gv,rv))
    (rv' : core.cell.Ref.Insts.CoreOpsDerefDeref.deref gv =
      .ok (TokenImage10 base token (Head14 mintB authB) 2#u8).copied_data.deref)
    (bp : solana_account_info.AccountInfo.try_borrow_data (a 16) = .ok (.Ok gp,rp))
    (rp' : core.cell.Ref.Insts.CoreOpsDerefDeref.deref gp =
      .ok (TokenImage10 base token (Head14 mintB payoutB) 0#u8).copied_data.deref)
    (empty : solana_account_info.AccountInfo.data_is_empty (a 14) = .ok true)
    (authPda : solana_pubkey.Pubkey.find_program_address (VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED masterB) pool =
      .ok ((a 14).key,hints.vault_authority))
    (vaultPda : solana_pubkey.Pubkey.create_program_address (VaultSeeds18 masterB hints.vault_token_account) pool =
      .ok (.Ok (a 12).key))
    (loaderId : solana_sdk_ids.bpf_loader.id = .ok loader)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) (systemId : solana_sdk_ids.system_program.id = .ok system)
    (hmeta : FiveMeta32 system token (a 11) (a 12) (a 16) (a 14) (a 15)) (o15 : (a 15).owner = loader)
    (rent : solana_rent.Rent) :
    pair_forest.plan_terminal_fee_v1 pool (Entry19 a) (a 0)
      (MasterValue12 masterB mintB tokenB deployment registry authority binding 1#u32 masterBump)
      ⟨profile,release,progB,.Withdrawal (WithdrawalValue19 masterB deployment dstB delivery 1#u32 payoutB)⟩ 11#usize hints true false rent =
      .ok (.Ok (.Spl (FRaw32 token a hints.vault_authority))) := by
  have b1 : core.convert.num.FromUsizeBool.from true = 1#usize := by rfl
  have w1 : Usize.wrapping_add (11#usize) (1#usize) = 12#usize := usize_add_eq _ _ _ (by decide)
  have w4 : Usize.wrapping_add (11#usize) (4#usize) = 15#usize := usize_add_eq _ _ _ (by decide)
  have w2 : Usize.wrapping_add (11#usize) (2#usize) = 13#usize := usize_add_eq _ _ _ (by decide)
  have w3 : Usize.wrapping_add (11#usize) (3#usize) = 14#usize := usize_add_eq _ _ _ (by decide)
  have v15 : Usize.wrapping_add (15#usize) (1#usize) = 16#usize := usize_add_eq _ _ _ (by decide)
  have v13 : Usize.wrapping_add (13#usize) (1#usize) = 14#usize := usize_add_eq _ _ _ (by decide)
  have v14 : Usize.wrapping_add (14#usize) (1#usize) = 15#usize := usize_add_eq _ _ _ (by decide)
  have e11 : Slice.index_usize (Entry19 a) 11#usize = .ok (a 11) := by simp [Entry19,Slice.index_usize]
  have e12 : Slice.index_usize (Entry19 a) 12#usize = .ok (a 12) := by simp [Entry19,Slice.index_usize]
  have e14 : Slice.index_usize (Entry19 a) 14#usize = .ok (a 14) := by simp [Entry19,Slice.index_usize]
  have e15 : Slice.index_usize (Entry19 a) 15#usize = .ok (a 15) := by simp [Entry19,Slice.index_usize]
  have e16 : Slice.index_usize (Entry19 a) 16#usize = .ok (a 16) := by simp [Entry19,Slice.index_usize]
  have c11 := clones 11 (by simp)
  have c12 := clones 12 (by simp)
  have c16 := clones 16 (by simp)
  have c14 := clones 14 (by simp)
  have c15 := clones 15 (by simp)
  obtain ⟨o11,o12,o13,x11,x12,x13,s11,s12,s13,w11,w12,w13,o14,s14,w14,x14,k15,s15,w15,x15⟩ := hmeta
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have programOk : processor.require_token_program_account (a 15) = .ok (.Ok ()) := by
    simp [processor.require_token_program_account,processor.supported_program_loader,
      k15,tokenId,loaderId,eqRow,core.cmp.impls.PartialEqShared.ne,
      core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,lift,bind_tc_eq,x15,o15,s15,w15]
  have five : vault.exact_five_withdrawal_accounts (Fee19 a) =
      .ok (.Ok (Array.make 5#usize [a 11,a 12,a 16,a 14,a 15]),fun _ => ()) :=
    exact_five_fee27 a unique fixed.1
  have distinct : (a 12).key ≠ (a 16).key := by
    intro eq; have bad := congrArg Fin.val (unique eq); norm_num at bad
  have hcore := identity_plan32 fixed pool token loader system (a 0) (a 11) (a 12) (a 16) (a 14) (a 15)
    (Fee19 a) masterB mintB tokenB payoutB authB deployment registry authority binding masterBump
    ⟨hints.vault_authority,hints.vault_token_account⟩ base gm gv gp rm rv rp 2#u8 five masterBytes tbytes mCtor pCtor aCtor
    bm rm' bv rv' bp rp' empty authPda vaultPda loaderId tokenId systemId
    ⟨o11,o12,o13,x11,x12,x13,s11,s12,s13,w11,w12,w13,o14,s14,w14,x14,k15,s15,w15,x15⟩ distinct
  unfold pair_forest.plan_terminal_fee_v1 pair_forest.terminal_fee_account_indices_v1
  simp only [Bool.false_eq_true, ite_false, Aeneas.Std.lift, bind_ok, b1, w1, w4, w2, w3, v15, v13, v14]
  obtain ⟨i0,i1,i2,i3,i4⟩ := AspisRefine.State.MarkerFold33.FeeV3.idx5 (11#usize) (12#usize) (16#usize)
    (14#usize) (15#usize)
  rw [i0,i1,i2,i3,i4]
  simp only [bind_ok, e11, e12, e14, e15, e16, c11, c12, c16, c14, c15,uncurry_apply_pair]
  have idx4 : Array.index_usize (Array.make 5#usize [a 11, a 12, a 16, a 14, a 15] (by simp)) 4#usize = .ok (a 15) := by rfl
  have feeF : pair_forest.terminal_fee_v1
      (⟨profile,release,progB,.Withdrawal (WithdrawalValue19 masterB deployment dstB delivery 1#u32 payoutB)⟩ :
        aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1) = .ok (1#u32,payoutB) :=
    AspisRefine.Pool.FeeV2.terminal_fee_fields _
  simp only [Fee19] at hcore
  simp [idx4,programOk,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,feeF,pCtor,
    pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault,hcore,FRaw32]

#print axioms fee_plan32

#print axioms fee_adjusted32
#print axioms checked_plan32
end AspisRefine.Fee32
end
