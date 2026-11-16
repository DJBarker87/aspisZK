import AspisAdapterDecodeAccounts
import AspisAdapterDeployment

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_accounts

theorem ok_outputs_eq {α : Type} (p : Result α) (x y : α)
    (hx : p = .ok x) (hy : p = .ok y) : x = y :=
  Result.ok_injective (hx.symm.trans hy)

theorem key_bytes (a : r1_pool_adapter.owned.OwnedAccount) (p : solana_pubkey.Pubkey)
    (b : Array U8 32#usize)
    (hk : r1_pool_adapter.owned.OwnedAccount.impl.key a = .ok p)
    (hb : solana_pubkey.Pubkey.to_bytes p = .ok b) :
    solana_pubkey.Pubkey.to_bytes a.key = .ok b := by
  have hp : a.key = p := Result.ok_injective hk
  simpa only [hp] using hb

theorem source_try_unit_ok {ε : Type}
    (p : Result (core.result.Result Unit ε)) (r : core.result.Result Unit ε)
    (v : Unit) (hp : p = .ok r)
    (hb : core.result.Result.Insts.CoreOpsTry.branch r = .ok (.Continue v)) :
    p = .ok (.Ok ()) := by
  cases v
  exact source_try_ok p r () hp hb

/-- Every authenticated master/checkpoint/lane is the actual successful decoder
result read from its named source account. Registry success is preserved. -/
theorem authenticate_source (program pool : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (lane : U8) (slot : U64)
    (a : r1_pool_adapter.AuthenticatedAsq8Accounts)
    (h : r1_pool_adapter.owned.authenticate_asq8_accounts program accounts pool lane slot = .ok (.Ok a)) :
    ∃ ma ca la ra ea mb cb lb,
      Slice.index_usize accounts 1#usize = .ok ma ∧
      Slice.index_usize accounts 2#usize = .ok ca ∧
      Slice.index_usize accounts 3#usize = .ok la ∧
      Slice.index_usize accounts 4#usize = .ok ra ∧
      Slice.index_usize accounts 5#usize = .ok ea ∧
      r1_pool_adapter.owned.OwnedAccount.data ma = .ok (.Ok mb) ∧
      r1_pool_adapter.decode_master_box mb = .ok (.Ok a.master) ∧
      r1_pool_adapter.owned.authenticate_invariant_release_registry program pool ma a.master ra ea slot = .ok (.Ok ()) ∧
      r1_pool_adapter.owned.OwnedAccount.data ca = .ok (.Ok cb) ∧
      r1_pool_adapter.decode_checkpoint_box cb = .ok (.Ok a.checkpoint) ∧
      r1_pool_adapter.owned.OwnedAccount.data la = .ok (.Ok lb) ∧
      r1_pool_adapter.decode_lane_from_pool_release lb = .ok (.Ok a.selected_lane) ∧
      solana_pubkey.Pubkey.to_bytes ma.key = .ok a.master_account ∧
      a.live_snapshot.deployment_domain = a.master.identity.deployment_domain ∧
      r1_pool_adapter.owned.require_readonly_account ma pool = .ok (.Ok ()) ∧
      a.master.identity.pool = a.master_account ∧
      a.live_snapshot.pool = a.master_account ∧
      a.checkpoint.deployment_domain = a.master.identity.deployment_domain ∧
      a.selected_lane.master = a.master_account := by
  unfold r1_pool_adapter.owned.authenticate_asq8_accounts at h
  accepted_steps h
  all_goals
    have hout := core.result.Result.Ok.inj (Result.ok_injective h)
    cases hout
    exact ⟨_,_,_,_,_,_,_,_,
      (by assumption),(by assumption),(by assumption),(by assumption),(by assumption),
      source_try_ok _ _ _ (by assumption) (by assumption),
      source_try_ok _ _ _ (by assumption) (by assumption),
      source_try_unit_ok _ _ _ (by assumption) (by assumption),
      source_try_ok _ _ _ (by assumption) (by assumption),
      source_try_ok _ _ _ (by assumption) (by assumption),
      source_try_ok _ _ _ (by assumption) (by assumption),
      source_try_ok _ _ _ (by assumption) (by assumption),
      key_bytes _ _ _ (by assumption) (by assumption),rfl,
      source_try_unit_ok _ _ _ (by assumption) (by assumption),
      (array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption)).trans
        (ok_outputs_eq _ _ _ (by assumption) (by assumption)),
      ok_outputs_eq _ _ _ (by assumption) (by assumption),
      array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption),
      (array_eq_of_ne_not_true _ _ _ (by assumption) (by assumption)).trans
        (ok_outputs_eq _ _ _ (by assumption) (by assumption))⟩

#print axioms authenticate_source
#print axioms ok_outputs_eq
#print axioms key_bytes
end AspisRefine.Adapter
