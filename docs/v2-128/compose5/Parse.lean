import compose5.Options
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace V2.Compose.Step3.Capture
open Aeneas Aeneas.Std AspisV2Pool AspisV2Pool.pair_forest_w24
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P V2.Funds10 V2.Funds10.Sample Pool

open vault core.slice.index
abbrev B32 := Array U8 32#usize
def part (x : Slice U8) (i j : Usize) :=
  core.slice.index.Slice.index (SliceIndexRangeUsizeSlice U8) x {start := i, «end» := j}
def rest (x : Slice U8) (i : Usize) :=
  core.slice.index.Slice.index (SliceIndexRangeFromUsizeSlice U8) x {start := i}
theorem exactArray {n : Usize} (x : Array U8 n) :
    token_array n x.to_slice = .ok (.Ok x) := by
  unfold token_array core.array.TryFromArrayCopySlice.try_from
  rw [dite_eq_left (by change x.to_slice.val.length = _; rw [Array.val_to_slice, x.property]),bind_ok]
  simp [core.result.Result.map_err]
  <;> rfl

theorem parse (x : Array U8 165#usize) (m a : B32) (b : Array U8 8#usize) (mi au : PK)
    (mint : part x.to_slice 0#usize 32#usize = .ok m.to_slice)
    (auth : part x.to_slice 32#usize 64#usize = .ok a.to_slice)
    (amt : part x.to_slice 64#usize 72#usize = .ok b.to_slice)
    (delegate : part x.to_slice 72#usize 108#usize = .ok (zeroData 36#usize))
    (state : x.to_slice.index_usize 108#usize = .ok 1#u8)
    (native : part x.to_slice 109#usize 121#usize = .ok (zeroData 12#usize))
    (delegated : part x.to_slice 121#usize 129#usize = .ok (Array.repeat 8#usize 0#u8).to_slice)
    (close : rest x.to_slice 129#usize = .ok (zeroData 36#usize))
    (hm : AspisV2Pool.solana_pubkey.Pubkey.new_from_array m = .ok mi)
    (ha : AspisV2Pool.solana_pubkey.Pubkey.new_from_array a = .ok au) :
    parse_legacy_token_account_v1 x.to_slice =
      .ok (.Ok ⟨mi,au,core.num.U64.from_le_bytes b,false,false,0#u64,false⟩) := by
  unfold part at mint auth amt delegate native delegated
  unfold rest at close
  have len : x.to_slice.len = 165#usize := by
    apply UScalar.val_eq_imp
    change x.to_slice.val.length = _
    rw [Array.val_to_slice, x.property]
  unfold parse_legacy_token_account_v1
  simp only [TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET,TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET,
    TOKEN_ACCOUNT_IS_NATIVE_OFFSET,TOKEN_ACCOUNT_STATE_OFFSET,TOKEN_ACCOUNT_DELEGATE_OFFSET,
    TOKEN_ACCOUNT_AMOUNT_OFFSET,TOKEN_ACCOUNT_MINT_OFFSET,TOKEN_ACCOUNT_AUTHORITY_OFFSET,
    LEGACY_SPL_TOKEN_ACCOUNT_BYTES,SPL_TOKEN_ACCOUNT_STATE_INITIALIZED,len,
    bne_self_eq_false,Bool.false_eq_true,↓reduceIte,mint,auth,amt,delegate,native,
    delegated,close,no_pubkey,no_u64,state,exactArray,hm,ha,bind_ok,lift,try_branch_ok]
  <;> rfl
#print axioms parse
end V2.Compose.Step3.Capture
