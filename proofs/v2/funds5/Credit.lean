import funds5.Balances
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

open V2.Funds3.SplVaultCustody24

theorem checked_credit {key identity amount plan}
    (h : vault.plan_legacy_deposit_transfer_from_identity_v1 p key identity a amount =
      .ok (.Ok plan)) :
    plan.vault_after.val = plan.vault_before.val + amount.val * splUnitScale plan.decimals ∧
    vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok plan.instruction.program_id := by
  unfold vault.plan_legacy_deposit_transfer_from_identity_v1 at h
  takeCall h pairfive hpfive
  obtain ⟨rfive,_⟩ := pairfive
  rcases rfive with five | err
  case Err => cases Result.ok_injective h
  takeCall h a0 ha0
  takeCall h a1 ha1
  takeCall h a2 ha2
  takeCall h a3 ha3
  takeCall h a4 ha4
  takeCall h token htoken
  takeCall h raw hraw
  takeCall h b hb
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  takeCall h b1 hb1
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  case inr => rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  takeCall h mint hmint
  takeCall h b2 hb2
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  tryValue h own hown
  takeCall h pairdata hpdata
  obtain ⟨rdata,_⟩ := pairdata
  rcases rdata with data | err
  case Err => cases Result.ok_injective h
  takeCall h s hs
  tryValue h parsed hparsed
  tryValue h src hsrc
  tryValue h dst hdst
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  case inr => rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  takeCall h pairref1 hpref1
  obtain ⟨rref1,_⟩ := pairref1
  rcases rref1 with ref1 | err
  case Err => cases Result.ok_injective h
  takeCall h s1 hs1
  tryValue h sender hsender
  takeCall h pairref2 hpref2
  obtain ⟨rref2,_⟩ := pairref2
  rcases rref2 with ref2 | err
  case Err => cases Result.ok_injective h
  takeCall h s2 hs2
  tryValue h receiver hreceiver
  takeCall h b3 hb3
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  takeCall h b4 hb4
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  takeCall h b5 hb5
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  takeCall h pair hv
  obtain ⟨v,_⟩ := pair
  takeCall h b6 hb6
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  takeCall h pair2 ha
  obtain ⟨auth,_⟩ := pair2
  takeCall h b7 hb7
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  rcases passGuard h with ⟨_,h⟩ | ⟨_,h⟩
  · rejectValue h
  tryValue h base hbase
  takeCall h sub hsub
  rcases sub with _ | x
  · rejectValue h
  takeCall h add hadd
  rcases add with _ | y
  · rejectValue h
  have checked := U64.checked_add_bv_spec receiver.amount base
  rw [show U64.checked_add receiver.amount base = some y from Result.ok_injective hadd] at checked
  takeCall h data4 hdata4
  takeCall h bs hbs
  takeCall h ss hss
  takeCall h data5 hdata5
  takeCall h data6 hdata6
  takeCall h m0 hm0
  takeCall h m1 hm1
  takeCall h m2 hm2
  takeCall h m3 hm3
  takeCall h metas hmetas
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  exact ⟨checked.2.1.trans (congrArg (receiver.amount.val + ·)
    (value_to_base_units_spl_spec _ _ _ hbase).2),htoken⟩

-- PROPOSED unsigned token readback at the exact call in PIN-3
-- pair_forest_w24.rs:3024-3064. SPL-R1 covers the signed wrapper.
def CreditReadback (a : Slice AI) (i : Usize) (plan : vault.LegacyDepositTransferPlanV1)
    (t : State) : Prop :=
  ∀ slice infos back src dest,
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice AI) a
      { start := i, «end» := Usize.wrapping_add i 5#usize } = .ok slice →
    vault.exact_transfer_account_infos_v1 slice = .ok (.Ok infos,back) →
    rt.invoke_copy_two_v1 () plan.instruction (Array.to_slice infos) 0#usize 2#usize =
      .ok (.Ok (src,dest), ()) → dest = t plan.vault

theorem unsigned_balance {key identity amount plan slice start t}
    (planned : vault.plan_legacy_deposit_transfer_from_identity_v1 p key identity slice amount =
      .ok (.Ok plan))
    (h : settle_deposit_transfer_24 rt p () a start (.Spl plan) = .ok (.Ok (), ()))
    (readback : CreditReadback a start plan t) :
    balance (t plan.vault) = plan.vault_before.val + amount.val * splUnitScale plan.decimals := by
  unfold settle_deposit_transfer_24 at h
  dsimp only at h
  rw [result_lift_eq_ok,bind_ok] at h
  takeCall h part hr
  takeCall h pair he
  obtain ⟨r,back⟩ := pair
  rcases r with infos | err
  case Err => cases Result.ok_injective h
  takeCall h ss hs
  cases Result.ok_injective hs
  takeTryPair h copies hc
  obtain ⟨src,dest⟩ := copies
  takeCall h result hv
  have eq := readback _ _ _ _ _ hr he hc
  rw [eq] at hv
  have ok := (Prod.mk.inj (Result.ok_injective h)).1
  rw [ok] at hv
  obtain ⟨parsed,parse,matchAmt⟩ := deposit_balance hv
  rw [parsed_balance parse,matchAmt,(checked_credit planned).1]

#print axioms checked_credit
#print axioms unsigned_balance
end V2.Funds5
