import funds5.Physical
import funds5.Salt
import funds3.Poseidon24Match
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace V2.Funds5
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open V2.Funds2.RuntimeRows24
open AspisV2Pool.pair_forest_w24
variable {p : PK} {a : Slice AI} {ix : Slice U8} {rent : solana_rent.Rent}

open V2.Funds.BoundedCollision V2.Funds2.CheckpointProvenance24
open V2.Funds3.Poseidon24Match
open AspisV2Pool.aspis_statement.pool_v1.f5w24_types
open V2.Funds.UtxoConservation24 V2.Funds.MerkleForest24

def PaymentFits (pay : PaymentPublic24) : Prop :=
  match pay with
  | .PrivateTransfer t => t.fee_amount.val < 2^30
  | .Withdrawal w => 0 < w.amount.val ∧ w.amount.val < 2^30 ∧ w.fee_amount.val < 2^30

theorem payment_fits {pay : PaymentPublic24}
    (h : pay.validate = .ok (.Ok ())) : PaymentFits pay := by
  have hlimit : aspis_statement.spend.VALUE_LIMIT = .ok 1073741824#u32 := by
    unfold aspis_statement.spend.VALUE_LIMIT; rfl
  unfold PaymentPublic24.validate at h
  cases pay with
  | PrivateTransfer t =>
    takeCall h b hb
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h
    takeCall h b1 hb1
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h
    takeCall h b2 hb2
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    case inr => cases Result.ok_injective h
    takeCall h b3 hb3
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    case inr => cases Result.ok_injective h
    takeCall h b4 hb4
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    case inr => cases Result.ok_injective h
    takeCall h m hm
    takeCall h b5 hb5
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h
    takeCall h b6 hb6
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    case inr => cases Result.ok_injective h
    takeCall h m1 hm1
    takeCall h b7 hb7
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h
    rw [hlimit,bind_ok] at h
    rcases passGuard h with ⟨_, h⟩ | ⟨small, h⟩
    · cases Result.ok_injective h
    exact Nat.lt_of_not_ge small
  | Withdrawal w =>
    takeCall h b hb
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h
    takeCall h b1 hb1
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h
    rcases passGuard h with ⟨_, h⟩ | ⟨nz, h⟩
    · cases Result.ok_injective h
    rw [hlimit,bind_ok] at h
    rcases passGuard h with ⟨_, h⟩ | ⟨small, h⟩
    · cases Result.ok_injective h
    takeCall h b2 hb2
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h
    takeCall h b3 hb3
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    case inr => cases Result.ok_injective h
    takeCall h b4 hb4
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    case inr => cases Result.ok_injective h
    takeCall h b5 hb5
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    case inr => cases Result.ok_injective h
    takeCall h m hm
    takeCall h b6 hb6
    rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
    · cases Result.ok_injective h
    rcases passGuard h with ⟨_, h⟩ | ⟨fee, h⟩
    · cases Result.ok_injective h
    exact ⟨Nat.pos_of_ne_zero (fun e => nz (UScalar.eq_of_val_eq e)),
      Nat.lt_of_not_ge small, Nat.lt_of_not_ge fee⟩

def poolPayment : (pay : PaymentPublic24) → PaymentFits pay → PublicPayment24
  | .PrivateTransfer t, fit =>
    ⟨.privateTransfer, t.asset_id.val, digest24OfArray t.anchor_root, digest24OfArray t.nullifier,
     some (digest24OfArray t.recipient_commitment), digest24OfArray t.change_commitment,
     ⟨0, by decide⟩, ⟨t.fee_amount.val,fit⟩, ⟨rfl,rfl⟩⟩
  | .Withdrawal w, fit =>
    ⟨.withdrawal, w.asset_id.val, digest24OfArray w.anchor_root, digest24OfArray w.nullifier,
     none, digest24OfArray w.change_commitment, ⟨w.amount.val,fit.2.1⟩,
     ⟨w.fee_amount.val,fit.2.2⟩, ⟨rfl,fit.1⟩⟩

theorem pay_match {pay : PaymentPublic24} (fit : PaymentFits pay) :
    (match pay with | .Withdrawal w => w.amount.val | .PrivateTransfer _ => 0) =
      (poolPayment pay fit).withdrawnAmount.val ∧
    (match pay with | .Withdrawal w => w.fee_amount.val | .PrivateTransfer t => t.fee_amount.val) =
      (poolPayment pay fit).feeAmount.val ∧
    (terminalPairLeaf24 poseidon24Ops (poolPayment pay fit)).isSome := by
  cases pay <;> exact ⟨rfl,rfl,rfl⟩

theorem pool_anchor {pay : PaymentPublic24} (fit : PaymentFits pay) {root}
    (e : pay.anchor_root = .ok root) :
    (poolPayment pay fit).anchorRoot = digest24OfArray root := by
  cases pay <;> unfold PaymentPublic24.anchor_root at e <;> cases Result.ok_injective e <;> rfl

theorem payment_of_return {req key lane ret bytes root i}
    (h : verify_return_data_w24 req key lane ret = .ok (.Ok (bytes,root,i))) :
    PaymentFits req.payment := by
  obtain ⟨_,_,_,_,_,enc,_⟩ := verify_return_data_w24_sound _ _ _ _ _ _ _ h
  unfold PaymentPublic24.encode at enc
  takeCall enc valid hv
  rcases valid with ⟨⟩ | err
  · exact payment_fits hv
  · rw [try_branch_err,bind_ok] at enc
    exact False.elim (from_residual_err_ne_ok _ err _ enc)

#print axioms payment_of_return
#print axioms pay_match
end V2.Funds5
