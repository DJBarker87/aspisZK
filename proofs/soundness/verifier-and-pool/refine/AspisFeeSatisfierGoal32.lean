import AspisFeeCarrierImage32
import AspisFeeCoherent32
import AspisFeeL1Statement30
import AspisFeeObsConsistent32
import AspisWithdrawCoherentWitness22
import AspisPoolHashWithdrawBundle4
import AspisPoolHashRegistryCorrected4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix25 AspisRefine.FeeL1 AspisRefine.Fee27 AspisRefine.Fee28
attribute [local instance] Classical.propDecidable

open AspisRefine.BorrowFix1 AspisRefine.Payment

def CompletedFee32 (pool token : solana_pubkey.Pubkey) (a : Fin 19 → solana_account_info.AccountInfo)
    (wire : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (images : Fin 19 → Slice U8) (lamports : PoolCellLamports) (rest : PhysicalAccountState)
    (base : account_write.AccountCopyV1) (bytes : Fin 19 → Array U8 32#usize)
    (payout : Array U8 32#usize) (inputs : pair_forest.TerminalInputsV1) (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (entry : EntryValue21) (entryImage : Array U8 192#usize)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14) (bump : U8) : Prop :=
  Completed32 pool token a wire slot rent runtime images lamports rest base bytes payout inputs markerImage seed dispatch verified entry entryImage g r bump ∧
  let root := WitnessRoot32 pool a wire (Cells19 a images) lamports rest dispatch
    (WPlan32 token a bump) (FPlan32 token a bump) verified
    ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩
    (PageAppend12 (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root))
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 1#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) payout) 1#u8)
  FeeLayer1Conclusion30 pool token a wire slot rent runtime runtime root 1#usize

def SatisfierGoal32
    (pool token loader system nativeLoader : solana_pubkey.Pubkey)
    (raw : Fin 19 → solana_account_info.AccountInfo)
    (deployment registry authority binding profile release : Array U8 32#usize)
    (masterBump checkpointBump laneBump rb eb : U8) (delay : U64) (hdelay : delay ≠ 0#u64) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (background : Background32) (digest : Array U8 32#usize) (hash : solana_hash.Hash)
    (base : account_write.AccountCopyV1) (rent : solana_rent.Rent) (runtime : processor.SolanaPoolCpiRuntimeV1)
    (lamports : PoolCellLamports) (rest : PhysicalAccountState) (slot : U64)
    (g : Fin 19 → Guard14) (r : Fin 19 → Release14) (back : Fin 19 → solana_account_info.AccountInfo → Unit)
    (fixed : Fixed10) (total : PubkeyBytesTotality14)
    (candidateC : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (thenRow : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
    (row : AspisRefine.Carrier26.OptionTry26)
    (ser : Bool → Bool → Array U8 32#usize → List U8) (msgSigner msgWritable : Fin 19 → Bool)
    (different : pool ≠ token) (verifierPool : (raw 9).key ≠ pool) (verifierToken : (raw 9).key ≠ token)
    (unique : Function.Injective (fun i => (raw i).key))
    (systemKey : (raw 6).key = system) (tokenKey : (raw 15).key = token)
    (guards : Function.Injective g) (handles : Function.Injective (fun i => (raw i).data))
    (delivery : Array U8 32#usize) (H : solana_hash.Hash)
    (hashes : H = hash → delivery = digest) : Prop :=
    ∃ (registryKey : solana_pubkey.Pubkey) (bytes : Fin 19 → Array U8 32#usize) (zero : solana_pubkey.Pubkey) (payout : Array U8 32#usize),
    let a := Accounts32 pool token loader system nativeLoader registryKey raw
    solana_pubkey.Pubkey.new_from_array registry = .ok registryKey ∧
    solana_pubkey.Pubkey.to_bytes registryKey = .ok registry ∧
    solana_pubkey.Pubkey.new_from_array ZeroKeyBytes20 = .ok zero ∧
    (∀ i, solana_pubkey.Pubkey.to_bytes (Key19 pool (V19 a) i) = .ok (bytes i)) ∧
    solana_pubkey.Pubkey.to_bytes (a 16).key = .ok payout ∧
    ∀ (_ : ∀ b ∈ [bytes 18,bytes 0,bytes 11,bytes 15,deployment,registry,authority,binding,bytes 1,bytes 13,profile,release,bytes 2,bytes 9,payout],
      NonzeroBytes18 b) (_ : hints.next_page = 0#u8),
    ∃ (wire : Slice U8) (requestImage : Array U8 388#usize) (m : Array U8 384#usize)
      (c : Array U8 192#usize) (l : Array U8 768#usize) (inputs : pair_forest.TerminalInputsV1)
      (markerImage : Array U8 208#usize) (seed : Array U8 32#usize)
      (ri : Array U8 128#usize) (ei : Array U8 192#usize) (result : TerminalResult18)
      (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize),
    inputs.request = ⟨profile,release,bytes 18,.Withdrawal (WithdrawalValue19 (bytes 0) deployment (bytes 13) delivery 1#u32 payout)⟩ ∧
    inputs.master = MasterValue12 (bytes 0) (bytes 11) (bytes 15) deployment registry authority binding 1#u32 masterBump ∧
    inputs.checkpoint = CheckpointValue19 (bytes 0) deployment checkpointBump ∧
    inputs.lane.master = bytes 0 ∧ inputs.lane.tree.next_leaf_index = 1#u64 ∧
    wire.val = requestImage.val ++ [hints.current_page,hints.next_page,hints.vault_authority,hints.vault_token_account] ∧
    aspis_statement.pool_v1.pair_forest_accounts.encode_pool_v1_pair_forest_checkpoint_v1 inputs.checkpoint = .ok (.Ok c) ∧
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker
      (MarkerPlain21 (bytes 0) deployment profile release) = .ok (.Ok markerImage) ∧
    nullifier.pack_pool_v1_pair_forest_marker_seed_v1 digest = .ok seed ∧ (∀ x ∈ seed.val, x.val < 128) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_v1 (Array.to_slice ri) =
      .ok (.Ok (AspisRefine.PoolHash4.RegistryDelay4 (bytes 0) authority binding rb delay)) ∧
    aspis_statement.pool_v1.verifier_registry.decode_verifier_registry_entry_v1 (Array.to_slice ei) =
      .ok (.Ok (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb)) ∧
    result.verified_afterstate.next_pair_index = 2#u64 ∧
    let images := FullImages32 (background a bytes payout wire) m c l (Page20 (bytes 2) inputs.lane) ri ei token base bytes payout
    let dispatch := Dispatch22 (V19 a) requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    ObsConsistent32 pool token loader system nativeLoader zero registryKey a bytes registry payout images inputs hints profile release rb eb
      digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 1#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8)
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) payout) 1#u8) markerImage H delivery ∧
    AllocationConsistent22 result nextImage resultImage ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells19 a images) →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      Obs32 pool token loader system nativeLoader registryKey a bytes payout inputs m c l ri ei images profile release rb eb
        hints digest seed hash base rent lamports g r back dispatch verified markerImage →
      AspisRefine.Carrier31.ObsCarrier31 pool (a 18) (g 18) (r 18) (images 18) (bytes 18) wire.val H delivery
        a (AccountBytes32 bytes payout) ser msgSigner msgWritable →
      CompletedFee32 pool token a wire slot rent runtime images lamports rest base bytes payout inputs markerImage seed dispatch verified
        (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority ∧
      solana_pubkey.Pubkey.create_program_address
        (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (a 1).key))
end AspisRefine.Fee32
end
