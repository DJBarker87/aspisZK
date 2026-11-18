import AspisDepositLoadRelative13

/-! Continue the independent write work on the very same inputs returned by
the relative load. The missing page selection and token stages are explicit. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix13
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12

/-- One page read and three primitive write observations. -/
def ObsWrite13 (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize)
    (pageImage : Array U8 8256#usize) (gP : core.cell.Ref (Slice U8))
    (rP : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 2) = .ok (.Ok gP,rP) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref gP = .ok (Array.to_slice pageImage) ∧
  account_write.write_account_data_v1 (a 1) 0#usize 768#usize (Array.to_slice inputs.next_lane_image) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 2) 128#usize 160#usize (Array.to_slice rootBytes) = .ok (.Ok ()) ∧
  account_write.write_account_data_v1 (a 2) 56#usize 58#usize
    (Array.to_slice (core.num.U16.to_le_bytes (U16.wrapping_add (2#u16) (1#u16)))) = .ok (.Ok ())

/-- Load and writes share one tuple, one lane image, and one append result.
The filled-two header is a candidate: its successful selection is not claimed. -/
theorem load_and_writes_relative13
    (pool token loader : solana_pubkey.Pubkey) (raw : Fin 8 → solana_account_info.AccountInfo)
    (poolBytes mint tokenBytes deployment registry authority binding : Array U8 32#usize)
    (masterBump laneBump : U8) (fixed : Fixed10)
    (sliceComparisonTotality13 : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (pubkeyEqTotality13 : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (isOkAndTotality13 : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (optionResultTotality13 : AspisContracts.CoreOptionResultCombinators.poolDeposit10)
    (asRefTotality13 : AspisContracts.SdkTypeModels.poolAsRef10)
    (nonzero : ∀ bytes ∈ [poolBytes,mint,tokenBytes,deployment,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (requestTarget : RequestCodecGoal12) (masterTarget : MasterCodecGoal12)
    (noteTarget : NoteCommitmentGoal12) (laneTarget : DepositLaneGoal12)
    (singleTarget : SingleOutputGoal12) (entryTarget : EntryLaneCodecGoal12)
    (appendTarget : PrepareAppendGoal12) (digestTarget : DigestEncodingGoal12)
    (chunksTotality13 : AspisContracts.CoreSliceIteratorModel.poolChunksM31_12) :
    let a := Accounts13 pool token loader raw
    ∃ (masterImage : Array U8 384#usize) (laneImage : Array U8 768#usize)
      (inputs : pair_forest.DepositInputsV1) (rootBytes : Array U8 32#usize),
      aspis_statement.atomic_statement.encode_digest_canonical inputs.append.root = .ok rootBytes ∧
      ∀ (pageImage : Array U8 8256#usize) (gM gL gP : core.cell.Ref (Slice U8))
        (rM rL rP : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit),
      ObsLoad13 pool a inputs.master inputs.lane masterImage laneImage gM gL rM rL →
      ObsWrite13 a inputs rootBytes pageImage gP rP →
      pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) OneData10 = .ok (.Ok inputs) ∧
      pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) 2#usize none
        (.ExistingSamePage ⟨(raw 1).key,0#u64,0#u64,2#u16⟩) inputs = .ok (.Ok ()) := by
  dsimp only
  obtain ⟨masterImage,laneImage,inputs,laneHeader,laneTail,amount,indexOne,sequence,canonical,
      counter,poolEq,load⟩ := load_relative13 pool token loader raw poolBytes mint tokenBytes deployment registry authority binding
    masterBump laneBump fixed sliceComparisonTotality13 pubkeyEqTotality13 isOkAndTotality13 optionResultTotality13 asRefTotality13 nonzero requestTarget masterTarget noteTarget laneTarget singleTarget entryTarget appendTarget chunksTotality13
  obtain ⟨rootBytes,encoded⟩ := digestTarget inputs.append.root canonical
  refine ⟨masterImage,laneImage,inputs,rootBytes,encoded,?_⟩
  intro pageImage gM gL gP rM rL rP obsLoad obsWrite
  have loaded := load gM gL rM rL obsLoad
  obtain ⟨pageBorrow,pageRead,writeLane,writeRoot,writeFilled⟩ := obsWrite
  exact ⟨loaded,write_existing_two12 (Accounts13 pool token loader raw) inputs
    ⟨(raw 1).key,0#u64,0#u64,2#u16⟩ rootBytes rfl encoded gL gP rL rP laneImage pageImage
    obsLoad.2.2.2.2.1 obsLoad.2.2.2.2.2.1 pageBorrow pageRead writeLane writeRoot writeFilled⟩

#print axioms load_and_writes_relative13
end AspisRefine.BorrowFix13
end
