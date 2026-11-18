import AspisDepositImages10
import AspisDepositJointInterface10

/-! Source-local observations needed by the joint satisfier. These are not
Layer 1 physical conclusions. No old physical borrow/copy contract is used. -/
set_option autoImplicit false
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

/-- Mint/authority bytes stay symbolic. Successful parsing fixes the amount
from the actual eight amount bytes, even when the earlier key SDK operations
are opaque. Only four tiny numeral cases are normalized here. -/
theorem parsed_image_amount10 (base : account_write.AccountCopyV1)
    (token : solana_pubkey.Pubkey) (headBytes : Array U8 64#usize) (n : Fin 4)
    (parsed : vault.LegacyTokenAccountV1)
    (success : vault.parse_legacy_token_account_v1
      (TokenImage10 base token headBytes (U8.ofNatCore n.val (by have := n.isLt; change n.val < 256; omega))).copied_data.deref =
      .ok (.Ok parsed)) : parsed.amount.val = n.val := by
  unfold vault.parse_legacy_token_account_v1 at success
  rw [amount_slice10,token_array_slice10] at success
  accepted_steps success
  all_goals
    have he := core.result.Result.Ok.inj (Result.ok_injective success)
    cases he
    simp_all only [Aeneas.Std.lift,Result.ok.injEq]
    subst_vars
    fin_cases n <;> rfl

#print axioms token_array_slice10
#print axioms amount_slice10
#print axioms parsed_image_amount10
end AspisRefine.BorrowFix10
end
