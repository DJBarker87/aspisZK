import AspisWithdrawObservations22
import AspisWithdrawBase60
import AspisWithdrawPage53
import AspisWithdrawWrites52
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix60
open AspisRefine.BorrowFix53
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix52
attribute [local instance] Classical.propDecidable

/-- Finite primitive SDK/runtime observations. There is exactly one combined
clear/invoke/read result. Its program attribution is explicit. -/
def Obs60 (nul p0 prev : Digest12) (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (a : Fin 17 → solana_account_info.AccountInfo) (bytes : Fin 18 → Array U8 32#usize) (o : Array U8 32#usize)
    (inputs : pair_forest.TerminalInputsV1) (m : Array U8 384#usize) (c : Array U8 192#usize)
    (l : Array U8 768#usize) (ri : Array U8 128#usize) (ei : Array U8 192#usize)
    (images : Fin 17 → Slice U8) (profile release : Array U8 32#usize) (rb eb : U8)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (digest seed : Array U8 32#usize)
    (hash : solana_hash.Hash) (base : account_write.AccountCopyV1) (rent : solana_rent.Rent)
    (lamports : PoolCellLamports) (g : Fin 17 → Guard14) (r : Fin 17 → Release14)
    (back : Fin 17 → solana_account_info.AccountInfo → Unit)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (markerImage : Array U8 208#usize) : Prop :=
  ObsPrepare60 nul pool token loader system nativeLoader a bytes o inputs m c l (Page53 p0 (bytes 2) prev inputs.lane)
    hints digest seed hash base rent (lamports (a 4).lamports) g r ∧
  ObsRegistry22 a registryKey (bytes 0) profile release rb eb ri ei g r ∧
  ObsVerifierClones22 a back ∧ ObsVerifierCall22 a dispatch verified.result_bytes ∧
  alloc.vec.Vec.into_boxed_slice alloc.alloc.Global (⟨Array.to_slice verified.result_bytes⟩ : alloc.vec.Vec U8) =
    .ok verified.authenticated.exact_bytes ∧
  ObsSigned21 token a (bytes 0) hints.vault_authority
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) o) 1#u8) back ∧
  ObsWrites52 a verified.next_lane_image (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root) markerImage ∧
  (∀ i, solana_account_info.AccountInfo.data_len (a i) = .ok (Slice.len (images i))) ∧
  (∀ i, solana_account_info.AccountInfo.data_is_empty (a i) = .ok (decide ((images i).val = []))) ∧
  (∀ i, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lamports (a i).lamports)) ∧
  processor.runtime_stack_height_v1 = .ok 1#usize ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok 1#usize ∧
  solana_program.program.set_return_data (Array.to_slice verified.result_bytes) = .ok ()

#print axioms Obs60
end AspisRefine.BorrowFix60
end
