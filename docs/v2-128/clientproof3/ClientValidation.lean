import ClientAmounts
import Forest
noncomputable section
namespace V2.ClientProof.Construction
open Aeneas Aeneas.Std AspisV2Client aspis_statement.pool_v1.f5w24_trace
open aspis_statement.pool_v1.f5w24_types aspis_statement.poseidon24
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 650000

open Aeneas.Std.Result
-- List comparison from funds5p/InitState, specialised below to the client instance.
private theorem allM_zip_eq_decide {α : Type} [DecidableEq α]
    (inst : core.cmp.PartialEq α α)
    (hne : ∀ x y : α, inst.ne x y = .ok (decide (x ≠ y))) :
    ∀ (l1 l2 : List α), l1.length = l2.length →
      List.allM (fun (xy : α × α) => do let b ← inst.ne xy.1 xy.2; ok (¬ b)) (List.zip l1 l2) =
        .ok (decide (l1 = l2))
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have hLen : xs.length = ys.length := Nat.succ.inj h
    simp only [List.zip_cons_cons, List.allM]
    rw [hne x y, bind_tc_ok, bind_tc_ok]
    by_cases hxy : x = y
    · subst hxy
      simp only [ne_eq, not_true_eq_false, decide_false, List.cons.injEq, true_and]
      exact allM_zip_eq_decide inst hne xs ys hLen
    · simp [hxy]; rfl

theorem array_eq_u8_iff {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = .ok (decide (a = b)) := by
  unfold core.array.equality.PartialEqArray.eq
  have hLen : a.length = b.length := by simp
  rw [ite_eq_left hLen]
  have h := allM_zip_eq_decide core.cmp.PartialEqU8
    (fun x y => by simp [core.cmp.impls.PartialEqU8.ne])
    a.val b.val (by rw [a.property, b.property])
  rw [h]; congr 1
  by_cases hab : a = b
  · subst hab; simp
  · have hne : a.val ≠ b.val := fun hv => hab ((Array.eq_iff a b).mpr hv)
    simp [hab, hne]


abbrev Address := Array U8 32#usize
def blank := Array.repeat 32#usize 0#u8
structure PublicFields (pool domain payout : Address) (fee asset : U32)
    (anchor nullifier change : Words) : Prop where
  poolSet : pool ≠ blank
  domainSet : domain ≠ blank
  payoutSet : fee = 0#u32 ↔ payout = blank
  assetBound : asset.val < 2147483647
  anchorBound : Forest.clean anchor
  nullifierBound : Forest.clean nullifier
  changeBound : Forest.clean change

theorem transferValid (p : PrivateTransferPublic24)
    (h : PublicFields p.pool p.deployment_domain p.fee_payout_token_account p.fee_amount
      p.asset_id p.anchor_root p.nullifier p.change_commitment)
    (fee : ¬p.fee_amount ≥ 1073741824#u32)
    (recip : Forest.clean p.recipient_commitment) :
    PaymentPublic24.validate (.PrivateTransfer p) = .ok (.Ok ()) := by
  have asset : ¬p.asset_id ≥ aspis_core.field.P := by
    unfold aspis_core.field.P; exact Nat.not_le.mpr h.assetBound
  have pay : decide (p.fee_amount = 0#u32) = decide (p.fee_payout_token_account = blank) :=
    decide_eq_decide.mpr h.payoutSet
  simp only [PaymentPublic24.validate,← show blank = Array.repeat 32#usize 0#u8 from rfl,
    array_eq_u8_iff,h.poolSet,h.domainSet,decide_false,bind_ok,Bool.false_eq_true,ite_false,
    asset,Forest.checked _ h.anchorBound,Forest.checked _ h.nullifierBound,
    Forest.checked _ h.changeBound,Forest.checked _ recip,ite_true,valueLimit,fee,pay,bne_self_eq_false]

theorem withdrawalValid (p : WithdrawalPublic24)
    (h : PublicFields p.pool p.deployment_domain p.fee_payout_token_account p.fee_amount
      p.asset_id p.anchor_root p.nullifier p.change_commitment)
    (fee : ¬p.fee_amount ≥ 1073741824#u32)
    (nz : p.amount ≠ 0#u32) (small : ¬p.amount ≥ 1073741824#u32)
    (dest : p.destination_token_account ≠ blank) :
    PaymentPublic24.validate (.Withdrawal p) = .ok (.Ok ()) := by
  have asset : ¬p.asset_id ≥ aspis_core.field.P := by
    unfold aspis_core.field.P; exact Nat.not_le.mpr h.assetBound
  have pay : decide (p.fee_amount = 0#u32) = decide (p.fee_payout_token_account = blank) :=
    decide_eq_decide.mpr h.payoutSet
  simp only [PaymentPublic24.validate,← show blank = Array.repeat 32#usize 0#u8 from rfl,
    array_eq_u8_iff,h.poolSet,h.domainSet,decide_false,bind_ok,Bool.false_eq_true,ite_false,
    asset,Forest.checked _ h.anchorBound,Forest.checked _ h.nullifierBound,
    Forest.checked _ h.changeBound,nz,small,dest,ite_true,valueLimit,fee,pay,bne_self_eq_false]

#print axioms transferValid
#print axioms withdrawalValid
end V2.ClientProof.Construction
