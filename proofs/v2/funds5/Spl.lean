import funds5.Master
import funds3.SplVaultCustody24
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
open V2.Funds3.SplVaultCustody24

-- V1 permits Frozen. The pass-three parser projection requires Initialized.
theorem parse_state {data parsed} (h : vault.parse_legacy_token_account_v1 data = .ok (.Ok parsed)) :
    Slice.index_usize data 108#usize = .ok 1#u8 := by
  unfold vault.parse_legacy_token_account_v1 at h
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h s hs
  tryValue h delegate hdelegate
  takeCall h state hstate
  rcases passGuard h with ⟨_, h⟩ | ⟨eq, h⟩
  · rejectValue h
  have one : state = vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED := by
    simpa only [bne_iff_ne,not_not] using eq
  rw [one] at hstate
  unfold vault.SPL_TOKEN_ACCOUNT_STATE_INITIALIZED vault.TOKEN_ACCOUNT_STATE_OFFSET at hstate
  exact hstate

theorem frozen_excluded {s : PhysicalAccountState24} {token sv}
    (frozen : Slice.index_usize (Slice.from (s (sv : SplVaultSpec24).vaultKey).copied_data.val
      (s sv.vaultKey).copied_data.property) 108#usize = .ok 2#u8) :
    ¬ SplVaultAccountSafe24 token sv s := by
  rintro ⟨_,_,_,_,parse,_⟩
  have eq := Result.ok_injective (frozen.symm.trans (parse_state parse))
  exact (by decide : (2#u8 : U8) ≠ 1#u8) eq

theorem withdrawal_balance {plan other data}
    (h : vault.validate_exact_withdrawal_delta_v1 a plan data other = .ok (.Ok ())) :
    ∃ parsed, vault.parse_legacy_token_account_v1 data = .ok (.Ok parsed) ∧
      parsed.amount = plan.vault_after := by
  unfold vault.validate_exact_withdrawal_delta_v1 at h
  takeCall h pair hpair
  obtain ⟨r, back⟩ := pair
  rcases r with five | err
  case Err => cases Result.ok_injective h
  takeCall h ai hai
  takeCall h ai1 hai1
  takeCall h ai2 hai2
  takeCall h ai3 hai3
  takeCall h ai4 hai4
  takeCall h b hb
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h b1 hb1
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h b2 hb2
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h b3 hb3
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h program hprogram
  takeCall h b4 hb4
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  tryValue h first hfirst
  tryValue h second hsecond
  takeCall h b5 hb5
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h b6 hb6
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h b7 hb7
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  rcases passGuard h with ⟨_, h⟩ | ⟨eq1, h⟩
  · rejectValue h
  rcases passGuard h with ⟨_, h⟩ | ⟨eq2, h⟩
  · rejectValue h
  exact ⟨_,hfirst,by simpa only [bne_iff_ne,not_not] using eq1⟩

theorem deposit_balance {plan other data}
    (h : vault.validate_exact_deposit_delta_v1 a plan other data = .ok (.Ok ())) :
    ∃ parsed, vault.parse_legacy_token_account_v1 data = .ok (.Ok parsed) ∧
      parsed.amount = plan.vault_after := by
  unfold vault.validate_exact_deposit_delta_v1 at h
  takeCall h pair hpair
  obtain ⟨r, back⟩ := pair
  rcases r with five | err
  case Err => cases Result.ok_injective h
  takeCall h ai hai
  takeCall h ai1 hai1
  takeCall h ai2 hai2
  takeCall h ai3 hai3
  takeCall h ai4 hai4
  takeCall h b hb
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h b1 hb1
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h b2 hb2
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h b3 hb3
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h program hprogram
  takeCall h b4 hb4
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  tryValue h first hfirst
  tryValue h second hsecond
  takeCall h b5 hb5
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h b6 hb6
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  takeCall h b7 hb7
  rcases passGuard h with ⟨_, h⟩ | ⟨_, h⟩
  · rejectValue h
  rcases passGuard h with ⟨_, h⟩ | ⟨eq1, h⟩
  · rejectValue h
  rcases passGuard h with ⟨_, h⟩ | ⟨eq2, h⟩
  · rejectValue h
  exact ⟨_,hsecond,by simpa only [bne_iff_ne,not_not] using eq2⟩

-- First readback projection of E2ESplRows.lean:501-518, for an occurrence
-- of the signed transfer in pair_forest_w24.rs:1321-1342.
def SignedReadback (m : AI) (a : Slice AI) (plan : vault.LegacyWithdrawalTransferPlanV1) (t : PhysicalAccountState24) : Prop :=
  ∀ infos back key v d,
    vault.exact_withdrawal_transfer_account_infos_v1 a = .ok (.Ok infos,back) →
    solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref m.key = .ok key →
    let bump := Array.to_slice (Array.make 1#usize [plan.authority_bump])
    let seeds := Array.to_slice (Array.make 3#usize [vault.POOL_V1_VAULT_AUTHORITY_SEED,key,bump])
    account_write.invoke_signed_copy_two_v1 plan.instruction (Array.to_slice infos)
      (Array.to_slice (Array.make 1#usize [seeds])) 0#usize 2#usize = .ok (.Ok (v,d)) →
    ∀ ai, Slice.index_usize (Array.to_slice infos) 0#usize = .ok ai → t ai.key = v

theorem spl_settle_read {m plan t}
    (clones : PoolAccountInfoCloneRow24)
    (readback : SignedReadback m a plan t)
    (h : settle_spl_plan_w24 m a plan = .ok (.Ok ())) :
    ∃ ai parsed, Slice.index_usize a 1#usize = .ok ai ∧
      vault.parse_legacy_token_account_v1 (t ai.key).copied_data.deref = .ok (.Ok parsed) ∧
      parsed.amount = plan.vault_after := by
  unfold settle_spl_plan_w24 at h
  takeCall h pair hpair
  obtain ⟨r,back⟩ := pair
  rcases r with v | err
  case Err => cases Result.ok_injective h
  takeCall h seed1 hseed1
  rw [result_lift_eq_ok,bind_ok,result_lift_eq_ok,bind_ok] at h
  rw [result_lift_eq_ok,bind_ok,result_lift_eq_ok,bind_ok] at h
  tryValue h copies hcopies
  obtain ⟨copyV,copyD⟩ := copies
  obtain ⟨parsed,parse,eq⟩ := withdrawal_balance h
  have read := readback _ _ _ _ _ hpair hseed1 hcopies
  unfold vault.exact_withdrawal_transfer_account_infos_v1 at hpair
  takeCall hpair first hfirst
  obtain ⟨r1,back1⟩ := first
  rcases r1 with five | err
  case Err => cases Result.ok_injective hpair
  takeCall hpair a0 ha0
  takeCall hpair c0 hc0
  obtain ⟨clone0,bk0⟩ := c0
  takeCall hpair a1 ha1
  takeCall hpair c1 hc1
  obtain ⟨clone1,bk1⟩ := c1
  takeCall hpair a2 ha2
  takeCall hpair c2 hc2
  obtain ⟨clone2,bk2⟩ := c2
  takeCall hpair a3 ha3
  takeCall hpair c3 hc3
  obtain ⟨clone3,bk3⟩ := c3
  takeCall hpair a4 ha4
  takeCall hpair c4 hc4
  obtain ⟨clone4,bk4⟩ := c4
  have hv := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective hpair)).1
  have firstIndex : Slice.index_usize (Array.to_slice v) 0#usize = .ok a0 := by
    rw [← hv,clones _ _ _ hc0]
    simp [Slice.index_usize,Array.to_slice,Array.make,Slice.from_val,Array.from_val]
  have post := read a0 firstIndex
  exact ⟨a0,parsed,ha0,by rw [post]; exact parse,eq⟩

theorem spl_debit {m plan t mint key dst auth amount balance destBalance decimals bump}
    (clones : PoolAccountInfoCloneRow24) (readback : SignedReadback m a plan t)
    (source : ∀ ai, Slice.index_usize a 1#usize = .ok ai → ai.key = key)
    (planned : vault.withdrawal_plan_from_checked_values_v1 mint key dst auth amount balance
      destBalance decimals bump = .ok (.Ok plan))
    (h : settle_spl_plan_w24 m a plan = .ok (.Ok ())) :
    ∃ parsed, vault.parse_legacy_token_account_v1 (t key).copied_data.deref = .ok (.Ok parsed) ∧
      parsed.amount.val + amount.val * splUnitScale decimals = balance.val := by
  obtain ⟨ai,parsed,ha,hp,eq⟩ := spl_settle_read clones readback h
  obtain ⟨_,scale,_,_,delta,_⟩ := withdrawal_plan_from_checked_values_v1_sound _ _ _ _ _ _ _ _ _ _ planned
  rw [source _ ha] at hp
  exact ⟨parsed,hp,by rw [eq,← scale]; exact delta⟩

#print axioms frozen_excluded
#print axioms deposit_balance
#print axioms spl_debit
end V2.Funds5
