import AspisWithdrawRelativePrepare21
import AspisWithdrawCheckpoint19
import AspisWithdrawMarkerValue21
import AspisWithdrawSettle21
import AspisWithdrawPrefixConsistency21
import AspisPoolHashRequestDecode2

/-! Round 56, part 1a. The public values of the withdrawal with separate digests, and the destination token account's owner field as a parameter.

Roles of the digests in the emitted withdrawal (Funs.lean of the Pool emission, read in this round):
* `a` : `public.anchor_root`. It is compared with the checkpoint's `global_root` (`validate_pair_forest_request_accounts_v1`) and with `common.historical_global_anchor`
  (`validate_pool_v1_pair_forest_terminal_statement_v1`, `HistoricalAnchorMismatch`); the Pool does not compare it with any retained root of the page.
* `n` : `public.nullifier`: the lane is `pool_v1_pair_forest_output_lane_v1 n` (`OutputLaneMismatch`), the marker's nullifier, the result's nullifier and the marker hash input.
* `c` : `public.change_commitment`: encoded and checked canonical, nothing else.
* `g` : the checkpoint's `global_root`; the marker's `retained_anchor_root` and the common value's `historical_global_anchor` are read from it. The emitted comparisons force `g = a`.
* `r` : the afterstate's `next_root` of the verified result.
`o` is the owner field of the destination token account image; the emitted delta check parses the destination copy but never compares the owner field. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix60
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.BorrowFix21 AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Round 60. The anchor sequence `seq` of the request is a parameter (round 56: the constant 1). -/
def WithdrawalValue60 (seq : U64) (a n c : Digest12) (master deployment destination : Array U8 32#usize) : WithdrawalPublic18 :=
  ⟨master,deployment,seq,a,n,1#u32,1#u32,destination,c⟩

/-- Round 60. The checkpoint value read by the withdrawal: its sequence `seq` and its eight lane sequences `lseq` are parameters
(round 56: the constants 1 and eight times 1). -/
def CheckpointValue60 (seq : U64) (lseq : Array U64 8#usize) (g : Digest12) (master deployment : Array U8 32#usize) (bump : U8) : Checkpoint18 :=
  ⟨bump,master,deployment,seq,g,lseq⟩

/-- Round 60. The marker's retained anchor sequence is the checkpoint's sequence `seq` (round 56: the constant 1). -/
def MarkerPlain60 (seq : U64) (g n : Digest12) (master deployment profile release : Array U8 32#usize) :
    aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1 :=
  ⟨.Withdrawal,master,deployment,n,seq,g,profile,release⟩

/-- Round 60. The master the withdrawal reads after a checkpoint: `has_checkpoint = true`, next checkpoint sequence `nx`, last lane sequences `mlast`
(round 56 / `MasterValue12`: `false`, 0, zeros). The identity, the mutable-authority policy and the full initialized-lane mask are as in `MasterValue12`. -/
def MasterValue60 (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8) (nx : U64) (mlast : Array U64 8#usize) :
    aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1 :=
  { bump := bump, identity := ⟨pool,mint,token,asset,deployment⟩
    verifier_policy := ⟨0#u8,registry,authority,binding⟩
    initialized_lane_mask := 255#u8, has_checkpoint := true
    next_checkpoint_sequence := nx
    last_checkpoint_lane_sequences := mlast }

/-- Round 60. The codec target for the checkpointed master, in the form of `MasterCodecGoal12` (which is proved by `master_codec3` only for
`has_checkpoint = false` and zero sequences): the emitted encoder succeeds and the emitted decoder returns the value. It is a premise of the tower until proved. -/
def MasterCodecGoal60 : Prop :=
  AspisContracts.CoreArraySliceOps.poolSliceArrayNe →
  ∀ (pool mint token deployment registry authority binding : Array U8 32#usize)
    (asset : U32) (bump : U8) (nx : U64) (mlast : Array U64 8#usize),
    (∀ bytes ∈ [pool,mint,token,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8)) → asset.val < 2147483647 → nx ≠ 0#u64 →
    (∀ n ∈ mlast.val, n.val ≤ 1048576) →
    ∃ bytes : Array U8 384#usize,
      aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_master_v1
        (MasterValue60 pool mint token deployment registry authority binding asset bump nx mlast) = .ok (.Ok bytes) ∧
      aspis_statement.pool_v1.pair_forest_accounts.decode_pool_v1_pair_forest_master_v1
        (Array.to_slice bytes) = .ok (.Ok (MasterValue60 pool mint token deployment registry authority binding asset bump nx mlast))

/-- `PrefixImages21` with the owner field of the destination token account image (index 13) a parameter `o`. -/
def PrefixImages60 (background : Fin 17 → Slice U8) (m : Array U8 384#usize)
    (c : Array U8 192#usize) (l : Array U8 768#usize) (p : Array U8 8256#usize)
    (token : solana_pubkey.Pubkey) (base : account_write.AccountCopyV1)
    (bytes : Fin 18 → Array U8 32#usize) (o : Array U8 32#usize) (i : Fin 17) : Slice U8 :=
  if i = 13 then (TokenImage10 base token (Head14 (bytes 11) o) 0#u8).copied_data.deref
  else PrefixImages21 background m c l p token base bytes i

def ObsTokenPlan60 (pool token loader system : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize) (o : Array U8 32#usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (base : account_write.AccountCopyV1)
    (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 11) = .ok (.Ok (g 11),r 11) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 11) = .ok (Array.to_slice MintImage14) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 12) = .ok (.Ok (g 12),r 12) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 12) =
    .ok (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) (1#u8)).copied_data.deref ∧
  solana_account_info.AccountInfo.try_borrow_data (a 13) = .ok (.Ok (g 13),r 13) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 13) =
    .ok (TokenImage10 base token (Head14 (bytes 11) o) (0#u8)).copied_data.deref ∧
  solana_account_info.AccountInfo.data_is_empty (a 14) = .ok true ∧
  solana_pubkey.Pubkey.find_program_address (VaultSeeds14 vault.POOL_V1_VAULT_AUTHORITY_SEED (bytes 0)) pool = .ok ((a 14).key,hints.vault_authority) ∧
  solana_pubkey.Pubkey.create_program_address (VaultSeeds18 (bytes 0) hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
  solana_sdk_ids.bpf_loader.id = .ok loader ∧
  vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token ∧ solana_sdk_ids.system_program.id = .ok system

/-- Validation parses the returned copies; it does not borrow either
source account again after the signed Token CPI. -/
theorem withdrawal_delta60 (fixed : Fixed10) (token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bump : U8)
    (unique : Function.Injective (fun i => (a i).key)) (tokenKey : (a 15).key = token)
    (base : account_write.AccountCopyV1) (mint authority destination : Array U8 32#usize)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok (a 11).key)
    (authorityCtor : solana_pubkey.Pubkey.new_from_array authority = .ok (a 14).key)
    (ownerKey : solana_pubkey.Pubkey) (destinationCtor : solana_pubkey.Pubkey.new_from_array destination = .ok ownerKey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token) :
    vault.validate_exact_withdrawal_delta_v1 (Token18 a) (Plan21 token a bump)
      (TokenImage10 base token (Head14 mint authority) 0#u8).copied_data.deref
      (TokenImage10 base token (Head14 mint destination) 1#u8).copied_data.deref = .ok (.Ok ()) := by
  have vp := token_parses14 base token (a 11).key (a 14).key mint authority 0#u8 mintCtor authorityCtor
  have dp := token_parses14 base token (a 11).key ownerKey mint destination 1#u8 mintCtor destinationCtor
  have eqRow := fixed.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  have d0 : core.num.U64.from_le_bytes (AmountArray10 0#u8) = 0#u64 := by rfl
  have d1 : core.num.U64.from_le_bytes (AmountArray10 1#u8) = 1#u64 := by rfl
  simp [vault.validate_exact_withdrawal_delta_v1,exact_five21 a unique fixed.1,
    Array.index_usize,Array.make_val,Plan21,tokenKey,tokenId,eqRow,
    core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,vp,dp,
    core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq,d0,d1]

/-- Signed settlement at the same five-info order and exact authority seed.
Copy metadata is retained; its two byte projections feed the proven delta. -/
theorem settle60 (fixed : Fixed10) (token : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bump : U8)
    (unique : Function.Injective (fun i => (a i).key)) (tokenKey : (a 15).key = token)
    (base v d : account_write.AccountCopyV1) (master mint authority destination : Array U8 32#usize)
    (back : Fin 17 → solana_account_info.AccountInfo → Unit) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (masterBytes : solana_pubkey.Pubkey.to_bytes (a 0).key = .ok master)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok (a 11).key)
    (authorityCtor : solana_pubkey.Pubkey.new_from_array authority = .ok (a 14).key)
    (ownerKey : solana_pubkey.Pubkey) (destinationCtor : solana_pubkey.Pubkey.new_from_array destination = .ok ownerKey)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (vbytes : v.copied_data.deref = (TokenImage10 base token (Head14 mint authority) 0#u8).copied_data.deref)
    (dbytes : d.copied_data.deref = (TokenImage10 base token (Head14 mint destination) 1#u8).copied_data.deref)
    (obs : ObsSigned21 token a master bump v d back) :
    pair_forest.settle_terminal_withdrawal_v1 solana runtime (Entry18 a) (a 0) 11#usize
      (some (Plan21 token a bump)) = .ok (.Ok (),runtime) := by
  obtain ⟨release,infos⟩ := withdrawal_infos21 fixed a unique back obs.1
  have delta := withdrawal_delta60 fixed token a bump unique tokenKey base mint authority destination
    mintCtor authorityCtor ownerKey destinationCtor tokenId
  rw [← vbytes,← dbytes] at delta
  have asref := fixed.2.2.2.2.2.2.2.2.1 _ _ masterBytes
  have end16 : Usize.wrapping_add 11#usize 5#usize = 16#usize := usize_add_eq _ _ _ (by decide)
  have ss : Array.to_slice (Array.make 5#usize [a 12,a 11,a 13,a 14,a 15]) = Settlement18 a := by
    apply Slice.ext; rfl
  have signed : Array.to_slice (Array.make 1#usize [Array.to_slice (Array.make 3#usize
      [vault.POOL_V1_VAULT_AUTHORITY_SEED,Array.to_slice master,Array.to_slice (Array.make 1#usize [bump])])]) =
      SignedSeeds18 master bump := by apply Slice.ext; rfl
  simp only [pair_forest.settle_terminal_withdrawal_v1,end16,lift,bind_ok,token_suffix21,infos,
    Plan21,asref,ss,signed,processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1,
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1]
  have copy := obs.2
  simp only [Plan21] at copy delta
  simp only [uncurry_apply_pair,ss,copy,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,delta]

-- Matching the local account abbreviation to its fixed metadata requires
-- transparent elaboration; this changes no reduction or resource limit.
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem token_plan60 (seq : U64) (nx : U64) (mlast : Array U64 8#usize) (fixed : Fixed10)
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize) (o : Array U8 32#usize) (ownerKey : solana_pubkey.Pubkey)
    (ownerCtor : solana_pubkey.Pubkey.new_from_array o = .ok ownerKey) (wa wn wc : Digest12)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (base : account_write.AccountCopyV1) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (unique : Function.Injective (fun i => (raw i).key)) (tokenKey : (raw 15).key = token)
    (returned : ∀ i, solana_pubkey.Pubkey.to_bytes
      (Key19 pool (Accounts20 pool token loader system nativeLoader raw) i) = .ok (bytes i))
    (obs : ObsTokenPlan60 pool token loader system (Accounts20 pool token loader system nativeLoader raw)
      bytes o hints base g r) :
    let a := Accounts20 pool token loader system nativeLoader raw
    pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0)
      (MasterValue60 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump nx mlast )
      ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue60 seq wa wn wc (bytes 0) deployment (bytes 13))⟩ 11#usize hints =
      .ok (.Ok (some (Plan21 token a hints.vault_authority))) := by
  dsimp only
  let a := Accounts20 pool token loader system nativeLoader raw
  change pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0)
    (MasterValue60 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump nx mlast )
    ⟨profile,release,bytes 17,.Withdrawal (WithdrawalValue60 seq wa wn wc (bytes 0) deployment (bytes 13))⟩ 11#usize hints =
    .ok (.Ok (some (Plan21 token a hints.vault_authority)))
  have uniqueA : Function.Injective (fun i => (a i).key)  := by simpa only [a,corrected_key20] using unique
  have ctor (i : Fin 17) : solana_pubkey.Pubkey.new_from_array (bytes ⟨i.val,by omega⟩) = .ok (a i).key :=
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
  have destParse := token_parses14 base token (a 11).key ownerKey (bytes 11) o 0#u8 (ctor 11) ownerCtor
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
  simp only [pair_forest.plan_terminal_withdrawal_v1,end16,lift,bind_ok,token_suffix21,
    tokenAt,programOk,WithdrawalValue60,
    c13,pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault,
    core.result.Result.Insts.CoreOpsTry.branch]
  simp [-corrected_key20,-corrected_data20,vault.plan_legacy_withdrawal_transfer_from_identity_v1,five,c13,
    Array.index_usize,Array.make_val,MasterValue60,WithdrawalValue60,tokenId,tbytes,c11,
    eqRow,tokenKey,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.cmp.PartialEq.ne.trait_default,
    core.array.equality.PartialEqArray.ne,byte_array_eq3,vault.require_token_owned_account,bm,rm,bv,rv,bd,rd,mint_parses14,sourceParse,destParse,
    empty,vault.withdrawal_vault_authority_v1,vault.withdrawal_vault_address_ok_v1,asref,authorityAddress,vaultMatch,
    systemId,built,
    o11,o12,o13,e11,e12,e13,s11,s12,s13,w11,w12,w13,o14,s14,w14,e14,k15,s15,w15,e15,d0,d1,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]


#print axioms withdrawal_delta60
#print axioms settle60
#print axioms token_plan60
end AspisRefine.BorrowFix60
end
