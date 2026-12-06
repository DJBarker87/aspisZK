import AspisAbsField

/-! EMISSION-RESTATED support: the terminal serializer's new fee guard.
The premise is exactly the canonical-zero byte rule plus, from the stage-7 emission (pin
e029f5d5622), the bound amount < VALUE_LIMIT = 2^30; not validator success. -/
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

def CanonicalFee (amount : U32) (payout : Array U8 32#usize) : Prop :=
  amount = 0#u32 ↔ payout.to_slice = (Array.repeat 32#usize 0#u8).to_slice

theorem validate_fee_of_canonical (amount : U32) (payout : Array U8 32#usize)
    (hfee : CanonicalFee amount payout) (hlt : amount.val < 2 ^ 30) :
    aspis_statement.pool_v1.payment_relation.validate_fee amount payout = .ok (.Ok ()) := by
  have hv : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
    unfold aspis_statement.spend.VALUE_LIMIT; rfl
  have hge : ¬ amount ≥ 1073741824#u32 := by
    change ¬ amount.val ≥ 1073741824
    rw [show (2:Nat) ^ 30 = 1073741824 from rfl] at hlt
    omega
  let zero := Array.repeat 32#usize 0#u8
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    payout.to_slice zero.to_slice (by intro x y; simp)
  have heq : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 payout zero =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 payout.to_slice zero.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq,
      Array.to_slice, Slice.length]
  rw [← heq] at hs
  cases he : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 payout zero with
  | ret b =>
      have hb : (b = true ↔ payout.to_slice = zero.to_slice) := by simpa [he] using hs
      have hz : ((decide (amount = 0#u32)) != b) = false := by
        change (amount = 0#u32 ↔ payout.to_slice = zero.to_slice) at hfee
        cases b <;> simp_all
      dsimp only [zero] at he
      simp only [aspis_statement.pool_v1.payment_relation.validate_fee, hv, if_neg hge, he,
        bind_ok, hz, Bool.false_eq_true, ite_false]
  | vis e k => simp [he] at hs
  | div => simp [he] at hs

#print axioms validate_fee_of_canonical
end AspisRefine.Semantic
