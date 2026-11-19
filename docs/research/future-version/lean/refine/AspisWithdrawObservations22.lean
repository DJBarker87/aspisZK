import AspisWithdrawRelativePrefix22
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix22
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21
attribute [local instance] Classical.propDecidable

def FullImages22 (ri : Array U8 128#usize) (ei : Array U8 192#usize)
    (images : Fin 17 → Slice U8) (i : Fin 17) : Slice U8 :=
  if i = 7 then Array.to_slice ri else if i = 8 then Array.to_slice ei else images i

def ObsRegistry22 (a : Fin 17 → solana_account_info.AccountInfo) (registryKey : solana_pubkey.Pubkey)
    (master profile release : Array U8 32#usize) (rb eb : U8)
    (ri : Array U8 128#usize) (ei : Array U8 192#usize) (g : Fin 17 → Guard14) (r : Fin 17 → Release14) : Prop :=
  solana_account_info.AccountInfo.try_borrow_data (a 7) = .ok (.Ok (g 7),r 7) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 7) = .ok (Array.to_slice ri) ∧
  solana_account_info.AccountInfo.try_borrow_data (a 8) = .ok (.Ok (g 8),r 8) ∧
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref (g 8) = .ok (Array.to_slice ei) ∧
  solana_pubkey.Pubkey.find_program_address (RegistrySeeds21 master) registryKey = .ok ((a 7).key,rb) ∧
  solana_pubkey.Pubkey.find_program_address (EntrySeeds21 master profile release) registryKey = .ok ((a 8).key,eb)

/-- Finite primitive SDK/runtime observations. There is exactly one combined
clear/invoke/read result. Its program attribution is explicit. -/
def Obs22 (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (m : Array U8 384#usize) (c : Array U8 192#usize)
    (l : Array U8 768#usize) (ri : Array U8 128#usize) (ei : Array U8 192#usize)
    (images : Fin 17 → Slice U8) (profile release : Array U8 32#usize) (rb eb : U8)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (digest seed : Array U8 32#usize)
    (hash : solana_hash.Hash) (base : account_write.AccountCopyV1) (rent : solana_rent.Rent)
    (lamports : PoolCellLamports) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (markerImage : Array U8 208#usize) : Prop :=
  ObsPrepare21 pool token loader system nativeLoader a bytes inputs m c l (Page20 (bytes 2) inputs.lane)
    hints digest seed hash base rent (lamports (a 4).lamports) g r ∧
  ObsRegistry22 a registryKey (bytes 0) profile release rb eb ri ei g r ∧
  ObsVerifierClones22 a back ∧ ObsVerifierCall22 a dispatch verified.result_bytes ∧
  alloc.vec.Vec.into_boxed_slice alloc.alloc.Global (⟨Array.to_slice verified.result_bytes⟩ : alloc.vec.Vec U8) =
    .ok verified.authenticated.exact_bytes ∧
  ObsSigned21 token a (bytes 0) hints.vault_authority
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) back ∧
  ObsWrites21 a verified.next_lane_image (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root) markerImage ∧
  (∀ i, solana_account_info.AccountInfo.data_len (a i) = .ok (Slice.len (images i))) ∧
  (∀ i, solana_account_info.AccountInfo.data_is_empty (a i) = .ok (decide ((images i).val = []))) ∧
  (∀ i, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lamports (a i).lamports)) ∧
  processor.runtime_stack_height_v1 = .ok 1#usize ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok 1#usize ∧
  solana_program.program.set_return_data (Array.to_slice verified.result_bytes) = .ok ()

/-- The actual call's source-determined instruction, reported setter and
registered verifier bytes are all exposed. The wrapper reads only once. -/
def VerifierConclusion22 (a : Fin 17 → solana_account_info.AccountInfo)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (reported : solana_pubkey.Pubkey)
    (returnedBytes : alloc.vec.Vec U8) (entry : EntryValue21) : Prop :=
  dispatch.selected_verifier = (a 9).key ∧
  solana_pubkey.Pubkey.to_bytes dispatch.selected_verifier = .ok entry.verifier_program ∧
  reported = dispatch.selected_verifier ∧
  account_write.invoke_for_return_data_v1 (VerifierInstruction18 a dispatch) (VerifierInfos18 a) =
    .ok (.Ok (some (reported,returnedBytes))) ∧
  (VerifierInstruction18 a dispatch).program_id = dispatch.selected_verifier ∧
  (VerifierInstruction18 a dispatch).data = dispatch.request_bytes ∧
  (VerifierInstruction18 a dispatch).accounts.val =
    [⟨(a 10).key,false,false⟩,⟨(a 0).key,false,false⟩,⟨(a 1).key,false,false⟩,
      ⟨(a 2).key,false,false⟩,⟨(a 7).key,false,false⟩,⟨(a 8).key,false,false⟩,⟨(a 16).key,false,false⟩]

/-- Independent supplements to the complete round-21 finite tables. -/
def AllocationConsistent22 (result : TerminalResult18) (nextImage : Array U8 768#usize)
    (resultImage : Array U8 792#usize) : Prop :=
  Functional13 [((⟨Array.to_slice resultImage⟩ : alloc.vec.Vec U8),Result.ok
    (VerifiedImage21 result nextImage resultImage).authenticated.exact_bytes)] ∧
  (VerifiedImage21 result nextImage resultImage).authenticated.exact_bytes =
    (⟨Array.to_slice resultImage⟩ : alloc.vec.Vec U8).deref

theorem allocation_consistent22 (result : TerminalResult18) (nextImage : Array U8 768#usize)
    (resultImage : Array U8 792#usize) : AllocationConsistent22 result nextImage resultImage :=
  return_allocation_consistent21 result nextImage resultImage

#print axioms allocation_consistent22
end AspisRefine.BorrowFix22
end
