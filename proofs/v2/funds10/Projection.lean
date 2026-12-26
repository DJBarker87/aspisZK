import Withdrawal

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
namespace V2.Funds10.Sample
open Aeneas Aeneas.Std Aeneas.Std.Result AspisV2Pool
open V2.Funds2.RuntimeRows24 V2.Funds5 V2.Funds5P

def Matches (k : Keys) : Prop :=
  AspisV2Pool.solana_pubkey.Pubkey.to_bytes k.master = .ok pk_master ∧
  AspisV2Pool.solana_pubkey.Pubkey.to_bytes k.vault = .ok pk_vault ∧
  AspisV2Pool.solana_pubkey.Pubkey.to_bytes k.mint = .ok pk_mint ∧
  AspisV2Pool.solana_pubkey.Pubkey.to_bytes k.authority = .ok pk_authority ∧
  AspisV2Pool.solana_pubkey.Pubkey.to_bytes k.token = .ok pk_token ∧
  AspisV2Pool.solana_pubkey.Pubkey.to_bytes k.recipient = .ok pk_dest ∧
  AspisV2Pool.solana_pubkey.Pubkey.to_bytes k.payout = .ok pk_payout

theorem payment_keys :
    (request.val.drop 121).take 32 = pk_master.val ∧
    (request.val.drop 281).take 32 = pk_dest.val ∧
    (request.val.drop 361).take 32 = pk_payout.val ∧
    before_vault.val.take 32 = pk_mint.val ∧
    (before_vault.val.drop 32).take 32 = pk_authority.val ∧
    (after_vault.val.drop 32).take 32 = pk_authority.val :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem observed_query (sdk : PoolPubkeyBytesRow) :
    ∃ k, Matches k ∧ logOf [.spend (withdrawal k)] = [withdrawal k] ∧
      (withdrawal k).data = request.to_slice ∧ (withdrawal k).ret = response.to_slice ∧
      (withdrawal k).serial = serialBytes ∧
      tokens after_dest = tokens before_dest + paid (withdrawal k).withdrawal ∧
      tokens after_payout = tokens before_payout + paid (withdrawal k).fee ∧
      tokens after_vault + outgoing (.spend (withdrawal k)) = tokens before_vault ∧
      tokens after_vault < tokens before_vault := by
  obtain ⟨m,_,hm⟩ := sdk.2 pk_master
  obtain ⟨v,_,hv⟩ := sdk.2 pk_vault
  obtain ⟨i,_,hi⟩ := sdk.2 pk_mint
  obtain ⟨a,_,ha⟩ := sdk.2 pk_authority
  obtain ⟨t,_,ht⟩ := sdk.2 pk_token
  obtain ⟨d,_,hd⟩ := sdk.2 pk_dest
  obtain ⟨f,_,hf⟩ := sdk.2 pk_payout
  obtain ⟨b,c,x,y,z⟩ := observed_deltas
  exact ⟨⟨m,v,i,a,t,d,f⟩,⟨hm,hv,hi,ha,ht,hd,hf⟩,rfl,rfl,rfl,rfl,x,y,z.trans rfl,by omega⟩

-- Remains conditional on a single named hypothesis (`processAtW24`) plus the
-- measured LiteSVM runs (owner decision of 18 Dec 2026).
theorem observed_call_w24 {p sys cb rb cl s t e k owner owner' n n'}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (run : processAtW24 p ⟨k,false⟩ cb cl s t e)
    (before : s k = ⟨owner,n,alloc.slice.Slice.into_vec before_vault.to_slice⟩)
    (after : t k = ⟨owner',n',alloc.slice.Slice.into_vec after_vault.to_slice⟩) :
    ∃ q, e = .spend q ∧ logOf [e] = [q] ∧ AcceptedW24 p q ∧
      paid q.withdrawal + paid q.fee = 287000 := by
  have b : cash ⟨k,false⟩ s = 970000 := by
    change balance (s k) = _
    rw [before,as_balance,observed_deltas.1]
  have c : cash ⟨k,false⟩ t = 683000 := by
    change balance (t k) = _
    rw [after,as_balance,observed_deltas.2.1]
  obtain ⟨q,h,l,auth,bal⟩ := one_call_w24 sdk run (by omega)
  exact ⟨q,h,l,auth,by omega⟩

#print axioms payment_keys
#print axioms observed_query
#print axioms observed_call_w24
end V2.Funds10.Sample
