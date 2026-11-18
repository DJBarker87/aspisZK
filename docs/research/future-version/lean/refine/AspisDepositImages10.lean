import AspisDepositLayer1Statement10
import AspisAmountOccurrenceFixtures3

/-! Small symbolic image/amount lemmas for the joint deposit witness.
Only the eight amount bytes and fixed layout tags are evaluated. Prefixes
remain symbolic, so mint and authority bytes are NOT forced equal. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix10
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix2 AspisRefine.BorrowFix3
open AspisRefine.Pool.VaultCons
attribute [local instance] Classical.propDecidable

def TokenImage10 (base : account_write.AccountCopyV1) (token : solana_pubkey.Pubkey) (headBytes : Array U8 64#usize) (n : U8) :
    account_write.AccountCopyV1 :=
  {base with copied_owner := token, copied_data := ⟨Slice.from
    (headBytes.val ++ [n] ++ List.replicate 43 (0#u8) ++
      [1#u8] ++ List.replicate 56 (0#u8)) (by
        simp only [headBytes.length_eq,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
        scalar_tac)⟩}

theorem token_image_amount10 (base : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (headBytes : Array U8 64#usize) (n : U8) :
    NonNative3 token (TokenImage10 base token headBytes n) ∧
      vaultAmount1 (TokenImage10 base token headBytes n) = some n.val := by
  have headLen : headBytes.val.length = 64 := by simpa using headBytes.length_eq
  have drop64 : headBytes.val.drop 64 = [] := List.drop_eq_nil_of_le (by omega)
  have drop109 : headBytes.val.drop 109 = [] := List.drop_eq_nil_of_le (by omega)
  have bytes : (TokenImage10 base token headBytes n).copied_data.deref.val =
      headBytes.val ++ [n] ++ List.replicate 43 (0#u8) ++
        [1#u8] ++ List.replicate 56 (0#u8) := by
    simp only [TokenImage10,alloc.vec.Vec.deref,alloc.vec.Vec.val,Slice.from_val]
  have size : (TokenImage10 base token headBytes n).copied_data.deref.val.length = 165 := by
    rw [bytes]
    simp only [headLen,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    norm_num
  have amount : ((TokenImage10 base token headBytes n).copied_data.deref.val.drop 64).take 8 =
      n :: List.replicate 7 (0#u8) := by
    rw [bytes]
    simp only [headLen,drop64,drop109,List.drop_append,List.drop_replicate,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil,List.take_append,List.take_replicate,
      Nat.reduceAdd,Nat.reduceSub,List.drop_zero,List.take_zero,List.nil_append,List.append_nil]
    rfl
  have native : ((TokenImage10 base token headBytes n).copied_data.deref.val.drop 109).take 4 =
      List.replicate 4 (0#u8) := by
    rw [bytes]
    simp only [headLen,drop64,drop109,List.drop_append,List.drop_replicate,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil,List.take_append,List.take_replicate,
      Nat.reduceAdd,Nat.reduceSub,List.drop_zero,List.drop_cons,
      List.drop_nil,List.replicate_zero,List.nil_append,List.take_nil]
    rfl
  have state : (TokenImage10 base token headBytes n).copied_data.deref.val[108]? = some (1#u8) := by
    rw [bytes]
    simp only [headLen,drop64,drop109,List.getElem?_append,List.length_append,List.length_replicate,
      List.length_cons,List.length_nil,Nat.reduceAdd,Nat.reduceLT,ite_true,ite_false,
      Nat.reduceSub,List.getElem?_cons_zero]
  exact ⟨⟨rfl,size,state,native⟩,by
    simp only [vaultAmount1,size,ite_true,amount,littleEndian1,little_endian_zero2,
      Nat.mul_zero,Nat.add_zero]⟩


def LaneCounter10 (header : Array U8 88#usize) (tail : Array U8 672#usize) : Slice U8 :=
  Slice.from (header.val ++ (1#u8 :: List.replicate 7 (0#u8)) ++ tail.val) (by
    have h := header.length_eq
    have t := tail.length_eq
    simp only [List.length_append,List.length_cons,List.length_replicate] at *
    scalar_tac)

theorem lane_counter10 (header : Array U8 88#usize) (tail : Array U8 672#usize) :
    (LaneCounter10 header tail).val.length = 768 ∧
    littleEndian1 (((LaneCounter10 header tail).val.drop 88).take 8) = 1 := by
  constructor
  · simp [LaneCounter10,header.length_eq,tail.length_eq]
  · have bytes : (((LaneCounter10 header tail).val.drop 88).take 8) =
        1#u8 :: List.replicate 7 (0#u8) := by
      simp [LaneCounter10,header.length_eq,List.drop_append,List.take_append]
    rw [bytes]
    simp [littleEndian1,little_endian_zero2]

theorem little_endian_bound10 (bytes : List U8) : littleEndian1 bytes < 256^bytes.length := by
  induction bytes with
  | nil => simp [littleEndian1]
  | cons b bs ih =>
      have bound := b.hmax
      norm_num [U8.max,U8.numBits] at bound
      simp only [littleEndian1,List.length_cons,Nat.pow_succ]
      omega

/-- Unchanged irrelevant accounts require their genuine eight-byte bound,
not a finite-state fixture that gives every key the Token owner. -/
theorem unchanged_transfer10 (token src dst key : solana_pubkey.Pubkey)
    (amount : Nat) (different : src ≠ dst) (ks : key ≠ src) (kd : key ≠ dst)
    (before : account_write.AccountCopyV1) (domain : NonNative3 token before) :
    RawEffect3 (.transfer src dst amount) key before before := by
  let bytes := (before.copied_data.deref.val.drop 64).take 8
  have length : bytes.length = 8 := by simp [bytes,domain.2.1]
  have bound : littleEndian1 bytes < 2^64 := by
    have h := little_endian_bound10 bytes
    rw [length] at h
    norm_num at h ⊢
    exact h
  have observed : vaultAmount1 before = some (littleEndian1 bytes) := by
    simp [vaultAmount1,domain.2.1,bytes]
  refine ⟨_,observed,bound,_,observed,bound,?_,?_⟩
  · simp [movement3,different,Ne.symm ks,Ne.symm kd]
  · intro _; rfl

#print axioms token_image_amount10
#print axioms lane_counter10
#print axioms little_endian_bound10
#print axioms unchanged_transfer10
end AspisRefine.BorrowFix10
end
