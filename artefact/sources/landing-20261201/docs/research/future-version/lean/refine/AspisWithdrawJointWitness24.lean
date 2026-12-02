import AspisWithdrawLayer1Statement24
import AspisWithdrawCoherentWitness22
import AspisWithdrawLayer1Statement22
import AspisDepositVault16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
def Layer1Conclusion24 (pool token : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1) (root : Execution21) (depth : Usize) : Prop :=
  LocalPhysical10 pool token (a 12).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.TerminalInputsV1) (header : history.RootPageHeaderV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1) (plan : vault.LegacyWithdrawalTransferPlanV1)
    (verified : pair_forest.TerminalVerifiedV1) (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (append : history.RootPageAppendOneV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (masterBytes : Array U8 32#usize),
    SourceSites18 pool a data slot rent runtime runtimeOut inputs header marker plan verified dispatch append ∧
    inputs.request.public = .Withdrawal pub ∧
    plan.instruction.program_id = token ∧ plan.vault = (a 12).key ∧ plan.mint = (a 11).key ∧
    plan.destination = (a 13).key ∧ plan.authority = (a 14).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = pub.amount.val * unit.val) ∧ 0 < plan.amount.val ∧
    TransferChecked10 token (a 12).key (a 11).key (a 13).key (a 14).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    instructionOp3 (plan.instruction,[pool]) = some (.transfer (a 12).key (a 13).key plan.amount.val) ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
    solana_pubkey.Pubkey.create_program_address
      (AuthoritySeeds18 masterBytes plan.authority_bump) pool = .ok (.Ok (a 14).key) ∧
    solana_pubkey.Pubkey.create_program_address
      (VaultSeeds18 masterBytes inputs.hints.vault_token_account) pool = .ok (.Ok (a 12).key) ∧
    ∃ (reported : solana_pubkey.Pubkey) (returnedBytes : alloc.vec.Vec U8)
      (entry : EntryValue21) (entryImage : Slice U8) (guard : Guard14) (release : Release14),
      solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok guard,release) ∧
      core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok entryImage ∧
      aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 entryImage = .ok (.Ok entry) ∧
      VerifierConclusion22 a dispatch reported returnedBytes entry ∧
      alloc.vec.Vec.into_boxed_slice alloc.alloc.Global returnedBytes = .ok verified.authenticated.exact_bytes ∧
      aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_result_v1 returnedBytes.deref =
        .ok (.Ok verified.authenticated.value)

def Completed24 (pool token : solana_pubkey.Pubkey) (a : Fin 18 → solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (images : Fin 18 → Slice U8) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (base : account_write.AccountCopyV1) (bytes : Fin 19 → Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (entry : EntryValue21) (entryImage : Array U8 192#usize)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14) (bump : U8) : Prop :=
  Completed22 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified entry entryImage g r bump ∧ LegacyRegistryMode24 pool a wire ∧
  let plan := Plan21 token a bump
  let marker : nullifier.PlannedPairForestNullifierMarkerV1 := ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩
  let append := PageAppend12 (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root)
  let root := WitnessRoot22 pool a wire (Cells18 a images) lamports rest dispatch plan verified marker append
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8)
  Layer1Conclusion24 pool token a wire slot rent runtime runtime root 1#usize

theorem legacy_mode_of_loaded24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (wire : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (loaded : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) wire = .ok (.Ok inputs))
    (flag : inputs.master.verifier_policy.flags = 0#u8) : LegacyRegistryMode24 pool a wire := by
  intro other otherLoaded
  have same := core.result.Result.Ok.inj (Result.ok_injective (loaded.symm.trans otherLoaded))
  subst other
  exact flag

theorem relative_whole_and_consistent24
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 18 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump rb eb : U8) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Fin 18 → Slice U8) (digest : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (slot : U64)
    (g : Fin 18 → Guard14) (r : Fin 18 → Release14) (back : Fin 18 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data)) :
    ∃ (registryKey : solana_pubkey.Pubkey) (bytes : Fin 19 → Array U8 32#usize) (zero : solana_pubkey.Pubkey),
    let a := Accounts22 pool token loader system nativeLoader registryKey raw
    solana_pubkey.Pubkey.new_from_array registry = .ok registryKey ∧
    solana_pubkey.Pubkey.to_bytes registryKey = .ok registry ∧
    solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool a i) = .ok (bytes i)) ∧
    ∀ closed : Closed22c,
    (∀ b ∈ [bytes 18,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9],
      NonzeroBytes18 b) → hints.next_page = 0#u8 →
    ∃ (wire : Slice U8) (requestImage : Array U8 388#usize) (m : Array U8 384#usize)
      (c : Array U8 192#usize) (l : Array U8 768#usize) (inputs : pair_forest.TerminalInputsV1)
      (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
      (ri : Array U8 128#usize) (ei : Array U8 192#usize) (result : TerminalResult18)
      (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    inputs.request = ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13))⟩ ∧
    inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump ∧
    inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok c) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain21 (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    result.verified_afterstate.next_pair_index = 2#u64 ∧
    let images := FullImages22 ri ei (PrefixImages21 background m c l (Page20 (bytes 2) inputs.lane) token base bytes)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    ObsConsistent21 pool token loader system nativeLoader zero registryKey a bytes registry images inputs hints profile release rb eb
      digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) markerImage ∧
    AllocationConsistent22 result nextImage resultImage ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      Obs22 pool token loader system nativeLoader registryKey a bytes inputs m c l ri ei images profile release rb eb
        hints digest seed hash base rent lamports g r back dispatch verified markerImage →
      Completed24 pool token a wire slot rent runtime images lamports rest base bytes inputs markerImage seed dispatch verified
        (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority ∧
      solana_pubkey.Pubkey.create_program_address
        (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (a 1).key)) := by
  obtain ⟨registryKey,bytes,zero,registryCtor,registryReturned,zeroCtor,returned,continuation⟩ :=
    relative_whole_and_consistent22c pool token loader system nativeLoader raw deployment registry authority binding profile release
      masterBump checkpointBump laneBump rb eb hints background digest hash base rent runtime lamports rest slot g r back
      fixed total candidateC different verifierPool verifierToken unique systemKey tokenKey guards handles
  refine ⟨registryKey,bytes,zero,registryCtor,registryReturned,zeroCtor,returned,?_⟩
  intro closed nonzero nextZero
  obtain ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,ri,ei,result,nextImage,resultImage,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,nextIndex,
    consistent,allocation,complete⟩ := continuation closed nonzero nextZero
  refine ⟨wire,requestImage,m,c,l,inputs,markerImage,seed,ri,ei,result,nextImage,resultImage,
    requestEq,masterEq,checkpointEq,laneMaster,indexOne,wireBytes,checkpointEncoded,markerEncoded,packed,ascii,nextIndex,
    consistent,allocation,?_⟩
  intro carried cloneRow obs
  obtain ⟨completed,checkpointAddress⟩ := complete carried cloneRow obs
  have mode := legacy_mode_of_loaded24 pool _ wire inputs completed.1.1 (by rw [masterEq]; rfl)
  have concluded := withdraw_layer1_24 thenRow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ completed.2.2.1 mode
  exact ⟨⟨completed,mode,concluded⟩,checkpointAddress⟩

/-- The candidate std row agrees with the finite checkpoint-selector observation. -/
theorem then_some_observation24
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24) :
    core.bool.Bool.then_some true (16#usize) = .ok (some (16#usize)) := thenRow true (16#usize)

#print axioms legacy_mode_of_loaded24
#print axioms relative_whole_and_consistent24
#print axioms then_some_observation24
end AspisRefine.BorrowFix24
end
