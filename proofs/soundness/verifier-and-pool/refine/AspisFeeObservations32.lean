import AspisFeePrefix32
import AspisWithdrawCarrierObs31
import AspisWithdrawJointTail21
import AspisPoolHashRequestDecode2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.Fee32
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.BorrowFix20 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.FeeL1 AspisRefine.Fee27 AspisRefine.Fee28
attribute [local instance] Classical.propDecidable

/-- Insert the fee payout at index 16, retaining the full eighteen-entry view. -/
def Lift32 {β : Type} (view : Fin 18 → β) (payout : β) (i : Fin 19) : β :=
  if i = 16 then payout else if h : i.val < 16 then view ⟨i.val,by omega⟩
  else view ⟨i.val - 1,by omega⟩

theorem vg_lift32 {β : Type} (view : Fin 18 → β) (payout : β) :
    Vg (Lift32 view payout) = view := by
  funext i
  fin_cases i <;> rfl

theorem vg_injective32 {β : Type} (f : Fin 19 → β) (hf : Function.Injective f) :
    Function.Injective (Vg f) := by
  intro i j h
  have e := congrArg Fin.val (hf h)
  apply Fin.ext
  by_cases hi : i.val < 16 <;> by_cases hj : j.val < 16 <;> simp [Vg,Vi,hi,hj] at e <;> omega

/-- Full entry images: registry images and the two-unit vault are selected before observations. -/
def ViewImages32 (background : Fin 19 → Slice U8) (m : Array U8 384#usize)
    (c : Array U8 192#usize) (l : Array U8 768#usize) (p : Array U8 8256#usize)
    (ri : Array U8 128#usize) (ei : Array U8 192#usize)
    (token : solana_pubkey.Pubkey) (base : account_write.AccountCopyV1)
    (bytes : Fin 19 → Array U8 32#usize) (i : Fin 18) : Slice U8 :=
  if i = 12 then (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 2#u8).copied_data.deref
  else FullImages22 ri ei (PrefixImages21 (Vg background) m c l p token base bytes) i

def FullImages32 (background : Fin 19 → Slice U8) (m : Array U8 384#usize)
    (c : Array U8 192#usize) (l : Array U8 768#usize) (p : Array U8 8256#usize)
    (ri : Array U8 128#usize) (ei : Array U8 192#usize)
    (token : solana_pubkey.Pubkey) (base : account_write.AccountCopyV1)
    (bytes : Fin 19 → Array U8 32#usize) (payout : Array U8 32#usize) : Fin 19 → Slice U8 :=
  Lift32 (ViewImages32 background m c l p ri ei token base bytes)
    (TokenImage10 base token (Head14 (bytes 11) payout) 0#u8).copied_data.deref

/-- Finite primitive SDK/runtime observations. There is exactly one combined
clear/invoke/read result. Its program attribution is explicit. -/
def Obs32 (pool token loader system nativeLoader registryKey : solana_pubkey.Pubkey)
    (a : Fin 19 → solana_account_info.AccountInfo) (bytes : Fin 19 → Array U8 32#usize)
    (payout : Array U8 32#usize) (inputs : pair_forest.TerminalInputsV1) (m : Array U8 384#usize) (c : Array U8 192#usize)
    (l : Array U8 768#usize) (ri : Array U8 128#usize) (ei : Array U8 192#usize)
    (images : Fin 19 → Slice U8) (profile release : Array U8 32#usize) (rb eb : U8)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1) (digest seed : Array U8 32#usize)
    (hash : solana_hash.Hash) (base : account_write.AccountCopyV1) (rent : solana_rent.Rent)
    (lamports : PoolCellLamports) (g : Fin 19 → Guard14) (r : Fin 19 → Release14)
    (back : Fin 19 → solana_account_info.AccountInfo → Unit)
    (dispatch : pair_forest_dispatch.PlannedPairForestDispatchV1) (verified : pair_forest.TerminalVerifiedV1)
    (markerImage : Array U8 208#usize) : Prop :=
  ObsPrepare32 pool token loader system nativeLoader a bytes payout back inputs m c l (Page20 (bytes 2) inputs.lane)
    hints digest seed hash base rent (lamports (a 4).lamports) g r ∧
  ObsRegistry22 (V19 a) registryKey (bytes 0) profile release rb eb ri ei (Vg g) (Vg r) ∧
  ObsVerifierClones22 (V19 a) (Vg back) ∧ ObsVerifierCall22 (V19 a) dispatch verified.result_bytes ∧
  alloc.vec.Vec.into_boxed_slice alloc.alloc.Global (⟨Array.to_slice verified.result_bytes⟩ : alloc.vec.Vec U8) =
    .ok verified.authenticated.exact_bytes ∧
  ObsSignedW32 token a (bytes 0) hints.vault_authority
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 1#u8)
    (TokenImage10 base token (Head14 (bytes 11) (bytes 13)) 1#u8) back ∧
  ObsSignedF32 token a (bytes 0) hints.vault_authority
    (TokenImage10 base token (Head14 (bytes 11) (bytes 14)) 0#u8)
    (TokenImage10 base token (Head14 (bytes 11) payout) 1#u8) back ∧
  ObsWrites21 (V19 a) verified.next_lane_image (digestEncoderBytes verified.authenticated.value.verified_afterstate.next_root) markerImage ∧
  (∀ i, solana_account_info.AccountInfo.data_len (a i) = .ok (Slice.len (images i))) ∧
  (∀ i, solana_account_info.AccountInfo.data_is_empty (a i) = .ok (decide ((images i).val = []))) ∧
  (∀ i, solana_account_info.AccountInfo.impl.lamports (a i) = .ok (lamports (a i).lamports)) ∧
  processor.runtime_stack_height_v1 = .ok 1#usize ∧
  solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok 1#usize ∧
  solana_program.program.set_return_data (Array.to_slice verified.result_bytes) = .ok ()

#print axioms vg_lift32
#print axioms vg_injective32
end AspisRefine.Fee32
end
