import AspisAdapterRegistry

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation

/-- The actual owned master is owner-checked against a Pool program whose bytes
passed the invariant-registry gate's pinned Pool-id check. -/
theorem owned_pool_account_authentication (program : solana_pubkey.Pubkey)
    (accounts : Slice r1_pool_adapter.owned.OwnedAccount) (data : Slice U8)
    (slot : core.result.Result U64 solana_program_error.ProgramError)
    (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2_owned program accounts data slot = .ok (.Ok bytes)) :
    ∃ ma pool poolId,
      Slice.index_usize accounts 1#usize = .ok ma ∧
      r1_pool_adapter.owned.require_readonly_account ma pool = .ok (.Ok ()) ∧
      r1_pool_adapter.pool_program_id = .ok poolId ∧
      solana_pubkey.Pubkey.to_bytes pool = .ok poolId := by
  obtain ⟨v,hv,_⟩ := stage2_owned_checked_statement program accounts data slot bytes h
  obtain ⟨request,a,pool,lane,current,candidate,_,_,_,ha,_⟩ :=
    validated_authentication program accounts data slot v hv
  obtain ⟨ma,ca,la,ra,ea,mb,cb,lb,hma,_,_,_,_,_,_,hregistry,_,_,_,_,_,_,hro,_,_,_,_⟩ :=
    authenticate_source program pool accounts lane current a ha
  obtain ⟨poolId,registryId,registryProgram,hpool,hbytes,_⟩ :=
    invariant_registry_success program pool ma ra ea a.master current hregistry
  exact ⟨ma,pool,poolId,hma,hro,hpool,hbytes⟩

#print axioms owned_pool_account_authentication
end AspisRefine.Adapter
