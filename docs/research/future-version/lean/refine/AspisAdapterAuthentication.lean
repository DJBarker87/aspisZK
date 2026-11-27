import AspisAdapterSuccess

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation
open aspis_statement.pool_v1.pair_forest_accounts

/-- Authentication constructs the live deployment from the decoded master. -/
theorem authenticate_live_deployment (program pool : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (lane : U8) (slot : U64)
    (a : r1_pool_adapter.AuthenticatedAsq8Accounts)
    (h : r1_pool_adapter.owned.authenticate_asq8_accounts program accounts pool lane slot = .ok (.Ok a)) :
    a.live_snapshot.deployment_domain = a.master.identity.deployment_domain := by
  unfold r1_pool_adapter.owned.authenticate_asq8_accounts at h
  accepted_steps h
  all_goals
    have hout := core.result.Result.Ok.inj (Result.ok_injective h)
    cases hout
    rfl

#print axioms authenticate_live_deployment
end AspisRefine.Adapter
