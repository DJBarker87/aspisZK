import funds5.Selection
import funds5.Forest
import funds4.NativePoolHandlers24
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
open V2.Funds3.WholeDispatch24 V2.Funds4.NativePoolHandlers24
open V2.Funds2.VaultCustody24 V2.Funds2.MarkerUniqueness24
open V2.Funds.DoubleSpend V2.Funds2.TheoremA5V2Pin2
variable {vs : List NativeVaultSpec24} {nv : NativeVaultSpec24}
    {enc : Digest24 → Array U8 40#usize} {cb : PoolCellBytes24} {rb : PoolRefBytes24}
    {cl : PoolCellLamports24} {pre post : State}

def Marked (cm : Array aspis_core.field.M31 10#usize) : Prop :=
  ∃ m, Array.index_usize cm 9#usize = .ok m ∧ m ≠ aspis_core.field.M31.ZERO

def OutputsMarked : PaymentPublic24 → Prop
  | .PrivateTransfer t => Marked t.recipient_commitment ∧ Marked t.change_commitment
  | .Withdrawal w => Marked w.change_commitment

theorem marked_ne {m b}
    (h : aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq m aspis_core.field.M31.ZERO = .ok b)
    (nz : ¬ b = true) : m ≠ aspis_core.field.M31.ZERO := by
  intro e
  subst m
  unfold aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq at h
  simp at h
  exact nz h

theorem payment_sentinel {pay : PaymentPublic24}
    (h : pay.validate = .ok (.Ok ())) : OutputsMarked pay := by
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
    rcases passGuard h with ⟨yes5, h⟩ | ⟨no5, h⟩
    · cases Result.ok_injective h
    takeCall h b6 hb6
    rcases passGuard h with ⟨yes6, h⟩ | ⟨no6, h⟩
    case inr => cases Result.ok_injective h
    takeCall h m1 hm1
    takeCall h b7 hb7
    rcases passGuard h with ⟨yes7, h⟩ | ⟨no7, h⟩
    · cases Result.ok_injective h
    exact ⟨⟨m,hm,marked_ne hb5 no5⟩,⟨m1,hm1,marked_ne hb7 no7⟩⟩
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
    rcases passGuard h with ⟨yes5, h⟩ | ⟨no5, h⟩
    case inr => cases Result.ok_injective h
    takeCall h m hm
    takeCall h b6 hb6
    rcases passGuard h with ⟨yes6, h⟩ | ⟨no6, h⟩
    · cases Result.ok_injective h
    exact ⟨m,hm,marked_ne hb6 no6⟩

theorem sentinel_of_return {req key lane ret bytes root i}
    (h : verify_return_data_w24 req key lane ret = .ok (.Ok (bytes,root,i))) :
    OutputsMarked req.payment := by
  obtain ⟨_,_,_,_,_,enc,_⟩ := verify_return_data_w24_sound _ _ _ _ _ _ _ h
  unfold PaymentPublic24.encode at enc
  takeCall enc valid hv
  rcases valid with ⟨⟩ | err
  · exact payment_sentinel hv
  · rw [try_branch_err,bind_ok] at enc
    exact False.elim (from_residual_err_ne_ok _ err _ enc)


#print axioms sentinel_of_return
end V2.Funds5
