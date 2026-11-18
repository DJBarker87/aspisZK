import AspisDepositSelect14

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix10
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13
attribute [local instance] Classical.propDecidable

def Head14 (mint authority : Array U8 32#usize) : Array U8 64#usize :=
  Array.make 64#usize (mint.val ++ authority.val) (by simp [Array.length_eq])

def MintImage14 : Array U8 82#usize :=
  Array.make 82#usize (List.replicate 45 (0#u8) ++ [1#u8] ++ List.replicate 36 (0#u8))

def ZeroSlice14 (n : Nat) (h : n ≤ Usize.max) : Slice U8 :=
  Slice.from (List.replicate n (0#u8)) (by simpa)

/-- Symbolic scan: a zero slice stays zero, without unfolding a concrete
iterator graph. The increasing index is bounded by the slice width. -/
theorem zero_scan14 (bytes : Slice U8) (zero : ∀ b ∈ bytes.val, b = 0#u8)
    (i : Usize) (bound : i.val ≤ bytes.val.length) :
    vault.require_zero_loop bytes false i = .ok false := by
  unfold vault.require_zero_loop
  rw [loop]
  simp only [vault.require_zero_loop.body, Bool.false_eq_true, ite_false]
  by_cases hi : i < Slice.len bytes
  · rw [if_pos hi]
    have idx : i.val < bytes.val.length := by simpa only [UScalar.lt_equiv,Slice.len_val] using hi
    have read : Slice.index_usize bytes i = .ok (0#u8) := by
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem idx,
        zero _ (List.getElem_mem idx)]
    rw [read]
    simp only [bind_ok,lift]
    have bb : (0#u8 != 0#u8) = false := by decide
    rw [bb]
    have next : (Usize.wrapping_add i (1#usize)).val = i.val + 1 := by
      rw [Usize.wrapping_add_val_eq]
      apply Nat.mod_eq_of_lt
      have width := bytes.property
      have maxb : Usize.max < UScalar.size .Usize := by
        cases System.Platform.numBits_eq <;> simp [UScalar.size,Usize.size,Usize.max,Usize.numBits, *]
      simp only [UScalar.ofNatCore_val_eq]
      omega
    simpa only [vault.require_zero_loop,vault.require_zero_loop.body,bind_ok,lift]
      using zero_scan14 bytes zero (Usize.wrapping_add i (1#usize)) (by rw [next]; omega)
  · simp [hi]
termination_by bytes.val.length - i.val
decreasing_by
  have width := bytes.property
  simp_wf
  have idx : i.val < bytes.val.length := by simpa only [UScalar.lt_equiv,Slice.len_val] using hi
  have maxb : Usize.max < UScalar.size .Usize := by
    cases System.Platform.numBits_eq <;> simp [UScalar.size,Usize.size,Usize.max,Usize.numBits, *]
  change bytes.val.length - (i.val + 1) % Usize.size < bytes.val.length - i.val
  have ms : Usize.max < Usize.size := by simpa only [UScalar.size,UScalarTy.Usize_numBits_eq,Usize.size,Usize.numBits] using maxb
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem zero_slice14 (n : Nat) (h : n ≤ Usize.max) :
    vault.require_zero (ZeroSlice14 n h) = .ok (.Ok ()) := by
  have scan := zero_scan14 (ZeroSlice14 n h) (by simp [ZeroSlice14]) (0#usize) (by simp)
  simp [vault.require_zero,scan]

theorem coption_pubkey_zero14 :
    vault.parse_coption_pubkey (ZeroSlice14 36 (by scalar_tac)) = .ok (.Ok none) := by
  have zero := zero_slice14 32 (by scalar_tac)
  simp [vault.parse_coption_pubkey,ZeroSlice14,Slice.len,Slice.index_usize,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    vault.token_array,core.array.TryFromArrayCopySlice.try_from,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,
    List.slice,zero,bind_tc_eq,lift,Array.from_val,Array.make_val,Slice.drop] at *
  rfl

theorem coption_u64_zero14 :
    vault.parse_coption_u64 (ZeroSlice14 12 (by scalar_tac)) = .ok (.Ok none) := by
  have zero := zero_slice14 8 (by scalar_tac)
  simp [vault.parse_coption_u64,ZeroSlice14,Slice.len,Slice.index_usize,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    vault.token_array,core.array.TryFromArrayCopySlice.try_from,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,
    List.slice,zero,bind_tc_eq,lift,Array.from_val,Array.make_val,Slice.drop] at *
  rfl

/-- The initialized mint has no mint or freeze authority. -/
theorem mint_parses14 :
    vault.parse_legacy_mint_v1 (Array.to_slice MintImage14) = .ok (.Ok ⟨0#u64,0#u8⟩) := by
  have pk := coption_pubkey_zero14
  simp only [ZeroSlice14,List.replicate] at pk
  simp [vault.parse_legacy_mint_v1,MintImage14,Array.to_slice,Array.make_val,Slice.len,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,
    vault.LEGACY_SPL_TOKEN_MINT_ACCOUNT_BYTES,vault.TOKEN_MINT_FREEZE_AUTHORITY_OFFSET,
    vault.TOKEN_MINT_INITIALIZED_OFFSET,vault.TOKEN_MINT_DECIMALS_OFFSET,vault.TOKEN_MINT_SUPPLY_OFFSET,
    Slice.index_usize,Slice.drop,List.slice,pk,vault.token_array,
    core.array.TryFromArrayCopySlice.try_from,Array.from_val,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,bind_tc_eq,lift]
  rfl

/-- The parser's only key observations are the two constructors at the
mint and authority slices. The amount bytes are a defined decoder term. -/
theorem token_parses14
    (base : account_write.AccountCopyV1) (token mintKey authorityKey : solana_pubkey.Pubkey)
    (mint authority : Array U8 32#usize) (n : U8)
    (mintCtor : solana_pubkey.Pubkey.new_from_array mint = .ok mintKey)
    (authorityCtor : solana_pubkey.Pubkey.new_from_array authority = .ok authorityKey) :
    vault.parse_legacy_token_account_v1
      (TokenImage10 base token (Head14 mint authority) n).copied_data.deref =
      .ok (.Ok ⟨mintKey,authorityKey,core.num.U64.from_le_bytes (AmountArray10 n),false,false,0#u64,false⟩) := by
  have pk := coption_pubkey_zero14
  have u64 := coption_u64_zero14
  simp only [ZeroSlice14,List.replicate] at pk u64
  simp [vault.parse_legacy_token_account_v1,TokenImage10,Head14,
    alloc.vec.Vec.deref,alloc.vec.Vec.val,Array.to_slice,Array.make_val,Slice.len,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,
    vault.LEGACY_SPL_TOKEN_ACCOUNT_BYTES,vault.TOKEN_ACCOUNT_DELEGATE_OFFSET,
    vault.TOKEN_ACCOUNT_STATE_OFFSET,vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED,
    vault.TOKEN_ACCOUNT_IS_NATIVE_OFFSET,vault.TOKEN_ACCOUNT_DELEGATED_AMOUNT_OFFSET,
    vault.TOKEN_ACCOUNT_CLOSE_AUTHORITY_OFFSET,vault.TOKEN_ACCOUNT_MINT_OFFSET,
    vault.TOKEN_ACCOUNT_AUTHORITY_OFFSET,vault.TOKEN_ACCOUNT_AMOUNT_OFFSET,
    Slice.index_usize,Slice.drop,List.slice,pk,u64,vault.token_array,
    core.array.TryFromArrayCopySlice.try_from,Array.from_val,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,mintCtor,authorityCtor,bind_tc_eq,lift,
    mint.length_eq,authority.length_eq,AmountArray10,List.drop_append,List.take_append,List.getElem?_append]
  constructor <;> rfl

#print axioms zero_scan14
#print axioms zero_slice14
#print axioms coption_pubkey_zero14
#print axioms coption_u64_zero14
#print axioms mint_parses14
#print axioms token_parses14
end AspisRefine.BorrowFix14
end
