import AspisWithdrawNextBoundary19
import AspisPoolHashPageDecode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix20
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
attribute [local instance] Classical.propDecidable

theorem word_decode_canonical20 (bytes : Array U8 4#usize) (x : U32)
    (success : aspis_core.field.M31.from_le_bytes bytes = .ok (some x)) :
    x.val < 2147483647 := by
  unfold aspis_core.field.M31.from_le_bytes at success
  simp only [lift,bind_ok] at success
  split at success
  next h => simp at success
  next h =>
    have same : core.num.U32.from_le_bytes bytes = x := by simpa using success
    subst x
    simp only [ge_iff_le,UScalar.le_equiv,aspis_core.field.P,UScalar.ofNatCore_val_eq] at h
    omega

/-- Successful plain digest parsing forces canonical output words. -/
theorem digest_decode_canonical20 (bytes : Array U8 32#usize) (digest : Digest12)
    (success : aspis_statement.atomic_statement.decode_digest_canonical bytes = .ok (.Ok digest)) :
    CanonicalWords11 digest := by
  unfold aspis_statement.atomic_statement.decode_digest_canonical at success
  accepted_steps success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
  all_goals
    intro x member
    simp only [Array.make_val,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals apply word_decode_canonical20; assumption

#print axioms word_decode_canonical20
#print axioms digest_decode_canonical20
end AspisRefine.BorrowFix20
end
