import AspisDepositImages10
import AspisDepositJointInterface10

/-! Source-local observations needed by the joint satisfier. These are not
Layer 1 physical conclusions. No old physical borrow/copy contract is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix10
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix2 AspisRefine.BorrowFix3
open AspisRefine.Pool AspisRefine.Pool.VaultCons
attribute [local instance] Classical.propDecidable

def AmountArray10 (n : U8) : Array U8 8#usize :=
  Array.make 8#usize [n,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]

theorem token_array_slice10 {N : Usize} (a : Array U8 N) :
    vault.token_array N (Array.to_slice a) = .ok (.Ok a) := by
  simp [vault.token_array,core.array.TryFromArrayCopySlice.try_from,
    core.result.Result.map_err,Array.to_slice,Array.eq_iff]

theorem amount_slice10 (base : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (headBytes : Array U8 64#usize) (n : U8) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      (TokenImage10 base token headBytes n).copied_data.deref
      {start := vault.TOKEN_ACCOUNT_AMOUNT_OFFSET, «end» := vault.TOKEN_ACCOUNT_DELEGATE_OFFSET} =
      .ok (Array.to_slice (AmountArray10 n)) := by
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index,TokenImage10,
    alloc.vec.Vec.deref,alloc.vec.Vec.val,headBytes.length_eq,
    vault.TOKEN_ACCOUNT_AMOUNT_OFFSET,vault.TOKEN_ACCOUNT_DELEGATE_OFFSET,
    List.slice,Array.to_slice,AmountArray10,Array.make,Slice.eq_iff]

/-- A real deposit wire shape: AS8D, version 1, no encrypted payload,
canonical zero owner/salt field encodings, amount one. -/
def OneData10 : Slice U8 := Slice.from
  ([65#u8,83#u8,56#u8,68#u8,1#u8,0#u8,0#u8,0#u8] ++
    List.replicate 32 (0#u8) ++ [1#u8,0#u8,0#u8,0#u8] ++
    List.replicate 4 (0#u8) ++ List.replicate 32 (0#u8)) (by simp; scalar_tac)

def RequestAmount10 : Array U8 4#usize := Array.make 4#usize [1#u8,0#u8,0#u8,0#u8]

theorem copy_array_slice10 {N : Usize} (a : Array U8 N) :
    core.array.TryFromArrayCopySlice.try_from N core.marker.CopyU8 (Array.to_slice a) = .ok (.Ok a) := by
  simp [core.array.TryFromArrayCopySlice.try_from,Array.to_slice,Array.eq_iff]

theorem request_amount_slice10 :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) OneData10
      {start := deposit_transport.INSTRUCTION_AMOUNT_OFFSET, «end» := 44#usize} =
      .ok (Array.to_slice RequestAmount10) := by
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index,OneData10,
    deposit_transport.INSTRUCTION_AMOUNT_OFFSET,List.slice,
    Array.to_slice,RequestAmount10,Array.make,Slice.eq_iff]

theorem mapped_source_ok10 {T E E' F : Type}
    (inst : core.ops.function.FnOnce F E E') (source : Result (core.result.Result T E))
    (r : core.result.Result T E) (f : F) (value : T)
    (observed : source = .ok r)
    (mapped : core.result.Result.map_err inst r f = .ok (.Ok value)) :
    source = .ok (.Ok value) := by
  cases r with
  | Ok old =>
    have same : old = value := core.result.Result.Ok.inj (Result.ok_injective mapped)
    simpa [same] using observed
  | Err error =>
    unfold core.result.Result.map_err at mapped
    obtain ⟨out,_,mapped⟩ := bind_ok_inv _ _ _ mapped
    have bad := Result.ok_injective mapped
    cases bad

theorem map_ok10 {T E E' F : Type} (inst : core.ops.function.FnOnce F E E') (f : F) (value : T) :
    core.result.Result.map_err inst (.Ok value : core.result.Result T E) f = .ok (.Ok value) := by rfl

theorem try_ok10 {T E : Type} (value : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok value : core.result.Result T E) = .ok (.Continue value) := by rfl

theorem request_scalar10 : core.num.U32.from_le_bytes RequestAmount10 = 1#u32 := by rfl

theorem decoded_request_amount10 (request : deposit.DepositRequestV1)
    (success : pair_forest.decode_pair_forest_deposit_instruction_v1 OneData10 = .ok (.Ok request)) :
    request.amount = 1#u32 := by
  unfold pair_forest.decode_pair_forest_deposit_instruction_v1
    deposit_transport.decode_deposit_instruction_with_magic_v1 at success
  rw [request_amount_slice10] at success
  simp only [bind_ok,uncurry_apply_pair] at success
  rw [copy_array_slice10] at success
  simp only [bind_ok,uncurry_apply_pair,map_ok10,try_ok10,request_scalar10] at success
  accepted_steps success
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective success)
    cases he
    exact (Result.ok_injective (show lift (1#u32) = .ok _ by assumption)).symm

theorem loaded_amount10 (pool : solana_pubkey.Pubkey)
    (a : Fin 8 → solana_account_info.AccountInfo) (inputs : pair_forest.DepositInputsV1)
    (success : pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) OneData10 = .ok (.Ok inputs)) :
    inputs.amount = 1#u32 := by
  have observed : ∃ request : deposit.DepositRequestV1,
      pair_forest.decode_pair_forest_deposit_instruction_v1 OneData10 = .ok (.Ok request) ∧
      inputs.amount = request.amount := by
    unfold pair_forest.load_deposit_inputs_v1 at success
    accepted_steps success
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective success)
      cases he
      refine ⟨_,?_,rfl⟩
      eapply mapped_source_ok10
      · assumption
      · assumption
  obtain ⟨request,decoded,same⟩ := observed
  exact same.trans (decoded_request_amount10 request decoded)

#print axioms token_array_slice10
#print axioms amount_slice10
#print axioms copy_array_slice10
#print axioms request_amount_slice10
#print axioms mapped_source_ok10
#print axioms map_ok10
#print axioms try_ok10
#print axioms request_scalar10
#print axioms decoded_request_amount10
#print axioms loaded_amount10
end AspisRefine.BorrowFix10
end
