import AspisWithdrawJointWitness60
import AspisWithdrawTxTail60

/-! Round 60. The tail of the withdrawal class statement as a definition. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix60
open AspisRefine.BorrowFix53
open AspisRefine.BorrowFix24 AspisRefine.BorrowFix22 AspisRefine.BorrowFix46 AspisRefine.PoolHash52 AspisRefine.BorrowFix52 AspisRefine.BorrowFix51
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix25
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix41 AspisRefine.BorrowFix42 AspisRefine.BorrowFix44 AspisRefine.BorrowFix45
open AspisRefine.Pool.VaultCons.Trace6
attribute [local instance] Classical.propDecidable

/-- Round 60. The part of the withdrawal class statement after the existential bundle (round 56 text, unchanged): the derived images, observation consistency, allocation consistency and the
implication from the observations to the completed stages and the transaction class. It is a definition only so that the statement of `tx_class60_withdrawalV1` elaborates within the 7000 MB limit of the standard command line. -/
def ClassTail60 (nul p0 prev : Digest12) (pool token loader system nativeLoader registryKey zero : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize) (o registry binding : Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (m : Array U8 384#usize) (c : Array U8 192#usize) (l : Array U8 768#usize)
    (ri : Array U8 128#usize) (ei : Array U8 192#usize) (result : TerminalResult18)
    (nextImage : Array U8 768#usize) (resultImage : Array U8 792#usize) (markerImage : Array U8 208#usize) (seed digest : Array U8 32#usize)
    (wire : Slice U8) (requestImage : Array U8 320#usize) (profile release : Array U8 32#usize) (rb eb : U8)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (hash : solana_hash.Hash) (base : account_write.AccountCopyV1)
    (rent : solana_rent.Rent) (slot : U64) (runtime : processor.SolanaPoolCpiRuntimeV1) (lamports : PoolCellLamports)
    (rest : PhysicalAccountState) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (back : Fin 17 → solana_account_info.AccountInfo → Unit) (background : Fin 17 → Slice U8) : Prop :=
    let images := FullImages22 ri ei (PrefixImages60 background m c l (Page53 p0 (bytes 2) prev inputs.lane) token base bytes o)
    let dispatch := Dispatch22 a requestImage
    let verified := VerifiedImage21 result nextImage resultImage
    let plan := Plan21 token a hints.vault_authority
    let marker : nullifier.PlannedPairForestNullifierMarkerV1 := ⟨.PopulateProgramOwnedZeroed,seed,markerImage⟩
    let append := PageAppend52 (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root)
    let root := WitnessRoot22 pool a wire (Cells18 a images) lamports rest dispatch plan verified marker append
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) o) 1#u8)
    ObsConsistent53 nul pool token loader system nativeLoader zero registryKey a bytes registry images inputs hints profile release rb eb
      digest seed hash rent g r back lamports dispatch verified
      (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
      (TokenImage10 base token (Head14 (bytes 11) o) 1#u8) markerImage ∧
    AllocationConsistent22 result nextImage resultImage ∧
    (AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried (Cells18 a images) →
      AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone →
      Obs60 nul p0 prev pool token loader system nativeLoader registryKey a bytes o inputs m c l ri ei images profile release rb eb
        hints digest seed hash base rent lamports g r back dispatch verified markerImage →
      CompletedFull60 pool token a wire slot rent runtime images lamports rest base bytes o inputs markerImage seed dispatch verified
        (RegistryEntry21 (bytes 0) (bytes 9) profile release binding eb) ei g r hints.vault_authority ∧
      solana_pubkey.Pubkey.create_program_address
        (CheckpointSeeds19 inputs.checkpoint.master inputs.checkpoint.checkpoint_sequence inputs.checkpoint.bump) pool = .ok (.Ok (a 1).key) ∧
      TxTail60 pool token system (a 12).key root)

end AspisRefine.BorrowFix60
end
